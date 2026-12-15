"use strict";
const fs = require("fs");
const path = require("path");

const extDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(extDir, "..", "..");
const zscSrc = path.join(repoRoot, "zsc");
const leanZensinSrc = path.join(repoRoot, "lean", "Zensin");
const runtimeSrc = path.join(zscSrc, "lean_runtime");
const bundledRoot = path.join(extDir, "bundled");
const bundledZsc = path.join(bundledRoot, "zsc");
const bundledRuntime = path.join(bundledZsc, "lean_runtime");

if (fs.existsSync(leanZensinSrc)) {
  fs.mkdirSync(runtimeSrc, { recursive: true });
  for (const entry of fs.readdirSync(leanZensinSrc, { withFileTypes: true })) {
    if (entry.isFile() && entry.name.endsWith(".lean")) {
      fs.copyFileSync(path.join(leanZensinSrc, entry.name), path.join(runtimeSrc, entry.name));
    }
  }
  const rootToolchain = path.join(repoRoot, "lean-toolchain");
  if (fs.existsSync(rootToolchain)) {
    fs.copyFileSync(rootToolchain, path.join(runtimeSrc, "lean-toolchain"));
  }
}

fs.rmSync(bundledRoot, { recursive: true, force: true });
fs.mkdirSync(bundledRuntime, { recursive: true });

for (const entry of fs.readdirSync(zscSrc, { withFileTypes: true })) {
  if (entry.isFile() && entry.name.endsWith(".py")) {
    fs.copyFileSync(path.join(zscSrc, entry.name), path.join(bundledZsc, entry.name));
  }
}

for (const entry of fs.readdirSync(runtimeSrc, { withFileTypes: true })) {
  if (entry.isFile()) {
    fs.copyFileSync(path.join(runtimeSrc, entry.name), path.join(bundledRuntime, entry.name));
  }
}

fs.copyFileSync(path.join(extDir, "lsp_tokens.zs"), path.join(bundledRoot, "lsp_tokens.zs"));

const lspBuild = path.join(repoRoot, "build", "lsp");
const report = path.join(lspBuild, "verified.json");
if (fs.existsSync(report)) {
  const wasm = path.join(lspBuild, "zensin-lsp.wasm");
  const { gate, sha256 } = JSON.parse(fs.readFileSync(report, "utf8"));
  const files = [wasm, path.join(__dirname, "wasm_stdio.cjs"), path.join(__dirname, "check_lsp.lean"),
    path.join(repoRoot, "proofs", "LspServer.lean"), path.join(extDir, "stdio.c"),
    ...fs.readdirSync(extDir).filter(n => /^lsp_.*\.zs$/.test(n)).map(n => path.join(extDir, n))];
  for (const file of files) {
    const hash = require("crypto").createHash("sha256").update(fs.readFileSync(file)).digest("hex");
    if (gate !== "Gate.LspServerGate" || hash !== sha256[path.basename(file)]) {
      throw new Error("Stale WASI server. Rebuild using scripts/build_lsp.py.");
    }
  }
  fs.copyFileSync(wasm, path.join(bundledRoot, "zensin-lsp.wasm"));
  fs.copyFileSync(path.join(__dirname, "wasm_stdio.cjs"), path.join(bundledRoot, "wasm_stdio.cjs"));
}
