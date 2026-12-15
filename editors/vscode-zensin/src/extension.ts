import * as cp from "child_process";
import * as fs from "fs";
import * as os from "os";
import * as path from "path";
import * as vscode from "vscode";
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions
} from "vscode-languageclient/node";
import { ZensinAuditTreeProvider } from "./auditTreeView";
import {
  extractObligationOverride,
  switchSourceAndProof,
  syncCompanionProofStubs
} from "./proofBridge";

let client: LanguageClient | undefined;

class VerifiedCPreviewProvider implements vscode.TextDocumentContentProvider {
  public readonly onDidChangeEmitter = new vscode.EventEmitter<vscode.Uri>();
  public readonly onDidChange = this.onDidChangeEmitter.event;

  public async provideTextDocumentContent(uri: vscode.Uri): Promise<string> {
    if (!client) {
      return "/* Zensin Language Server is starting... */\n";
    }
    const sourceUri = decodeURIComponent(uri.query);
    const res = await client.sendRequest<{ verified: boolean; cSource: string }>(
      "zensin/previewVerifiedC",
      { uri: sourceUri }
    );
    return res.cSource;
  }
}

function execFileCapture(
  cmd: string,
  args: string[],
  timeoutMs = 3000,
  cwd?: string,
  env?: NodeJS.ProcessEnv
): Promise<{ ok: boolean; stdout: string }> {
  return new Promise((resolve) => {
    cp.execFile(
      cmd,
      args,
      {
        cwd,
        env,
        timeout: timeoutMs,
        windowsHide: true
      },
      (err, stdout) => {
        resolve({ ok: !err, stdout: typeof stdout === "string" ? stdout : "" });
      }
    );
  });
}

function execFileOk(
  cmd: string,
  args: string[],
  timeoutMs = 2500,
  cwd?: string
): Promise<boolean> {
  return execFileCapture(cmd, args, timeoutMs, cwd).then((r) => r.ok);
}

async function findPythonExecutable(): Promise<string | undefined> {
  const candidates =
    process.platform === "win32"
      ? ["py", "python", "python3"]
      : ["python3", "python"];
  for (const cmd of candidates) {
    const ok = await execFileOk(cmd, [
      "-c",
      "import sys; sys.exit(0 if sys.version_info >= (3, 9) else 1)"
    ]);
    if (ok) {
      return cmd;
    }
  }
  return undefined;
}

export function extractExpectedLeanVersion(pinnedToolchain: string): string {
  const trimmed = pinnedToolchain.trim();
  if (!trimmed) {
    return "";
  }
  const afterColon = trimmed.includes(":") ? trimmed.split(":").pop()!.trim() : trimmed;
  return afterColon.replace(/^v(?=\d)/, "");
}

function pinnedToolchainToElanDir(pinnedToolchain: string): string {
  return pinnedToolchain.trim().replace(/\//g, "--").replace(/:/g, "---");
}

async function resolvePinnedLeanToolchain(
  workspaceRoot?: string,
  extensionPath?: string
): Promise<string> {
  const candidates: string[] = [];
  if (workspaceRoot) {
    candidates.push(path.join(workspaceRoot, "lean-toolchain"));
    candidates.push(path.join(workspaceRoot, "build", "lean", "lean-toolchain"));
  }
  const extBase = extensionPath || path.resolve(__dirname, "..");
  candidates.push(path.join(extBase, "bundled", "zsc", "lean_runtime", "lean-toolchain"));
  candidates.push(path.resolve(extBase, "..", "..", "lean-toolchain"));

  for (const cand of candidates) {
    try {
      const content = (await fs.promises.readFile(cand, "utf8")).trim();
      if (content) {
        return content;
      }
    } catch {
      // Try next candidate
    }
  }
  return "";
}

export function matchesLeanVersion(stdout: string, expectedVer: string): boolean {
  if (!expectedVer) {
    return true;
  }
  const m = stdout.match(/Lean\s+\(?version\s+([^\s,)]+)/i);
  if (!m) {
    return false;
  }
  const reportedCore = m[1].split("+")[0];
  const expectedCore = expectedVer.split("+")[0];
  if (expectedCore.startsWith("nightly-")) {
    return reportedCore === expectedCore || reportedCore.endsWith(`-${expectedCore}`);
  }
  return reportedCore === expectedCore;
}

export async function hasUsableLeanToolchain(
  workspaceRoot?: string,
  extensionPath?: string
): Promise<boolean> {
  const exe = process.platform === "win32" ? "lake.exe" : "lake";
  const elanHome = process.env.ELAN_HOME || path.join(os.homedir(), ".elan");
  const elanLake = path.join(elanHome, "bin", exe);
  const pinned = await resolvePinnedLeanToolchain(workspaceRoot, extensionPath);
  const expectedVer = extractExpectedLeanVersion(pinned);

  // 1. If a pinned `lean-toolchain` exists under `~/.elan/toolchains/<slug>/bin/lake`,
  //    verify that exact toolchain directly without triggering network downloads!
  if (pinned) {
    const exactDir = pinnedToolchainToElanDir(pinned);
    const exactLake = path.join(elanHome, "toolchains", exactDir, "bin", exe);
    const exactRes = await execFileCapture(exactLake, ["--version"]);
    if (exactRes.ok && matchesLeanVersion(exactRes.stdout, expectedVer)) {
      return true;
    }
  }

  // 2. Probe `lake --version` on PATH and `~/.elan/bin/lake` (checking version output
  //    against the workspace's / Zensin's pinned `lean-toolchain` version!).
  const probeEnv = pinned ? { ...process.env, ELAN_TOOLCHAIN: pinned } : process.env;
  for (const cand of ["lake", elanLake]) {
    const res = await execFileCapture(cand, ["--version"], 3000, workspaceRoot, probeEnv);
    if (res.ok && matchesLeanVersion(res.stdout, expectedVer)) {
      return true;
    }
  }

  // 3. Scan `~/.elan/toolchains/*` for an installed toolchain matching `expectedVer`
  try {
    const toolchainsDir = path.join(elanHome, "toolchains");
    const entries = await fs.promises.readdir(toolchainsDir, { withFileTypes: true });
    for (const entry of entries) {
      if (entry.isDirectory()) {
        const tcLake = path.join(toolchainsDir, entry.name, "bin", exe);
        const res = await execFileCapture(tcLake, ["--version"]);
        if (res.ok && matchesLeanVersion(res.stdout, expectedVer)) {
          return true;
        }
      }
    }
  } catch {
    // `~/.elan/toolchains` not present
  }
  return false;
}

async function resolveServerCommand(
  extensionPath: string,
  workspaceRoot: string | undefined
): Promise<{ command: string; args: string[]; cwd?: string; env: NodeJS.ProcessEnv; pythonMissing: boolean; standalone?: boolean }> {
  const cfg = vscode.workspace.getConfiguration("zensin");
  const custom = cfg.get<string[]>("server.command", []);

  const pyPaths: string[] = [];
  if (workspaceRoot && fs.existsSync(path.join(workspaceRoot, "zsc", "__init__.py"))) {
    pyPaths.push(workspaceRoot);
  }
  const bundledDir = path.join(extensionPath, "bundled");
  if (fs.existsSync(bundledDir)) {
    pyPaths.push(bundledDir);
  }
  if (process.env.PYTHONPATH) {
    pyPaths.push(process.env.PYTHONPATH);
  }
  const env: NodeJS.ProcessEnv = {
    ...process.env,
    PYTHONPATH: pyPaths.join(path.delimiter)
  };

  if (custom.length > 0) {
    const standalone = /^zensin-lsp(\.exe)?$/i.test(path.basename(custom[0])) ||
      custom.some(arg => path.basename(arg) === "wasm_stdio.cjs");
    return { command: custom[0], args: custom.slice(1), cwd: workspaceRoot, env, pythonMissing: false, standalone };
  }
  if (cfg.get<string>("server.mode", "proving") === "standalone") {
    const wasm = path.join(bundledDir, "zensin-lsp.wasm");
    const host = path.join(bundledDir, "wasm_stdio.cjs");
    if (!fs.existsSync(wasm) || !fs.existsSync(host)) {
      throw new Error("Standalone server missing. Run scripts/build_lsp.py before packaging.");
    }
    return { command: process.execPath, args: ["--no-warnings", host, wasm],
      env: { ...process.env, ELECTRON_RUN_AS_NODE: "1" }, pythonMissing: false, standalone: true };
  }
  const pyCmd = await findPythonExecutable();
  if (!pyCmd) {
    const fallback = process.platform === "win32" ? "python" : "python3";
    return { command: fallback, args: ["-m", "zsc", "lsp", "--stdio"], cwd: workspaceRoot, env, pythonMissing: true };
  }
  return { command: pyCmd, args: ["-m", "zsc", "lsp", "--stdio"], cwd: workspaceRoot, env, pythonMissing: false };
}

async function checkAndPromptLeanToolchain(
  cfg: vscode.WorkspaceConfiguration,
  workspaceRoot: string | undefined,
  extensionPath: string
): Promise<void> {
  if (cfg.get<string>("verifyOnSave", "lean-kernel") !== "lean-kernel") {
    return;
  }
  if (await hasUsableLeanToolchain(workspaceRoot, extensionPath)) {
    return;
  }
  const choice = await vscode.window.showInformationMessage(
    "Zensin: Lean 4 toolchain (elan / lake) not found yet. Fast diagnostics & hovers are active; install Lean 4 to unlock kernel proof verification.",
    "Open Lean 4 Setup Guide"
  );
  if (choice === "Open Lean 4 Setup Guide") {
    const cmds = await vscode.commands.getCommands(true);
    if (cmds.includes("lean4.doc.showSetupGuide")) {
      await vscode.commands.executeCommand("lean4.doc.showSetupGuide");
    } else {
      await vscode.env.openExternal(vscode.Uri.parse("https://lean-lang.org/install/"));
    }
  }
}

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  const wsFolder = vscode.workspace.workspaceFolders?.[0]?.uri.fsPath;
  const srv = await resolveServerCommand(context.extensionPath, wsFolder);
  const cfg = vscode.workspace.getConfiguration("zensin");

  if (srv.pythonMissing) {
    const pick = await vscode.window.showErrorMessage(
      "Zensin Language Server requires Python 3.9+ on PATH (syntax highlighting remains active).",
      "Install Python 3"
    );
    if (pick === "Install Python 3") {
      await vscode.env.openExternal(vscode.Uri.parse("https://www.python.org/downloads/"));
    }
    return;
  }

  // Non-blocking async background check for a usable Lean 4 toolchain:
  if (!srv.standalone) void checkAndPromptLeanToolchain(cfg, wsFolder, context.extensionPath);

  const serverOptions: ServerOptions = {
    command: srv.command,
    args: srv.args,
    options: { cwd: srv.cwd, env: srv.env }
  };

  const clientOptions: LanguageClientOptions = {
    // Coexist cleanly with `leanprover.lean4`: register ONLY `.zs` and `.zsg`!
    documentSelector: [
      { scheme: "file", language: "zensin" },
      { scheme: "file", language: "zensin-grow" }
    ],
    initializationOptions: {
      leanWorkspacePath: cfg.get<string>("lean.workspacePath", ""),
      verifyOnSave: cfg.get<string>("verifyOnSave", "lean-kernel")
    }
  };

  client = new LanguageClient("zensinLsp", "Zensin Proving Language Server", serverOptions, clientOptions);

  if (srv.standalone) {
    // This mode has no filesystem, compiler service or proof-writing commands.
    await client.start();
    return;
  }

  const auditTree = new ZensinAuditTreeProvider(() => client);
  const cPreview = new VerifiedCPreviewProvider();

  context.subscriptions.push(
    vscode.window.registerTreeDataProvider("zensinAuditSurface", auditTree),
    vscode.workspace.registerTextDocumentContentProvider("zensin-c", cPreview),
    vscode.commands.registerCommand(
      "zensin.switchSourceProof",
      async (uri?: string, line?: number, character?: number) => {
        if (client) {
          await switchSourceAndProof(client, uri, line, character);
        }
      }
    ),
    vscode.commands.registerCommand("zensin.syncProofStubs", async (uri?: string) => {
      if (client) {
        await syncCompanionProofStubs(client, uri);
        auditTree.refresh(uri);
      }
    }),
    vscode.commands.registerCommand(
      "zensin.extractObligationOverride",
      async (uri?: string, obligationId?: string) => {
        if (client) {
          await extractObligationOverride(client, uri, obligationId);
          auditTree.refresh(uri);
        }
      }
    ),
    vscode.commands.registerCommand("zensin.previewVerifiedC", async (argUri?: string) => {
      const targetUri = argUri ?? vscode.window.activeTextEditor?.document.uri.toString();
      if (!targetUri) {
        return;
      }
      const previewUri = vscode.Uri.parse(
        `zensin-c:///VerifiedPreview.c?${encodeURIComponent(targetUri)}`
      );
      cPreview.onDidChangeEmitter.fire(previewUri);
      const doc = await vscode.workspace.openTextDocument(previewUri);
      await vscode.languages.setTextDocumentLanguage(doc, "c");
      await vscode.window.showTextDocument(doc, {
        viewColumn: vscode.ViewColumn.Beside,
        preview: true
      });
    }),
    vscode.commands.registerCommand("zensin.refreshAuditSurface", () => auditTree.refresh()),
    vscode.commands.registerCommand(
      "zensin.jumpToLocation",
      async (uriStr: string, line: number, character: number) => {
        const doc = await vscode.workspace.openTextDocument(vscode.Uri.parse(uriStr));
        const pos = new vscode.Position(line, character);
        const ed = await vscode.window.showTextDocument(doc, { selection: new vscode.Range(pos, pos) });
        ed.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenter);
      }
    ),
    vscode.window.onDidChangeActiveTextEditor((ed) => {
      if (ed && (ed.document.languageId === "zensin" || ed.document.languageId === "zensin-grow")) {
        auditTree.refresh(ed.document.uri.toString());
      }
    })
  );

  await client.start();
  client.onNotification("zensin/verificationUpdated", (params: { uri?: string }) => {
    auditTree.refresh(params?.uri);
    if (params?.uri) {
      const pUri = vscode.Uri.parse(`zensin-c:///VerifiedPreview.c?${encodeURIComponent(params.uri)}`);
      cPreview.onDidChangeEmitter.fire(pUri);
    }
  });
  auditTree.refresh();
}

export async function deactivate(): Promise<void> {
  if (client) {
    await client.stop();
    client = undefined;
  }
}
