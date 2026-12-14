import * as vscode from "vscode";
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions
} from "vscode-languageclient/node";
import { ZensinAuditTreeProvider } from "./auditTreeView";
import { switchSourceAndProof, syncCompanionProofStubs } from "./proofBridge";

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

function resolveServerCommand(workspaceRoot: string | undefined): { command: string; args: string[]; cwd?: string } {
  const cfg = vscode.workspace.getConfiguration("zensin");
  const custom = cfg.get<string[]>("server.command", []);
  if (custom.length > 0) {
    return { command: custom[0], args: custom.slice(1), cwd: workspaceRoot };
  }
  const pyCmd = process.platform === "win32" ? "py" : "python3";
  return { command: pyCmd, args: ["-m", "zsc", "lsp", "--stdio"], cwd: workspaceRoot };
}

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  const wsFolder = vscode.workspace.workspaceFolders?.[0]?.uri.fsPath;
  const srv = resolveServerCommand(wsFolder);
  const cfg = vscode.workspace.getConfiguration("zensin");

  const serverOptions: ServerOptions = {
    command: srv.command,
    args: srv.args,
    options: { cwd: srv.cwd }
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
