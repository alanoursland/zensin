"use strict";
const fs = require("fs");
const path = require("path");

const extDir = path.resolve(__dirname, "..");
const repoRoot = path.resolve(extDir, "..", "..");
const zscSrc = path.join(repoRoot, "zsc");
const bundledRoot = path.join(extDir, "bundled");
const bundledZsc = path.join(bundledRoot, "zsc");
const bundledRuntime = path.join(bundledZsc, "lean_runtime");

fs.rmSync(bundledRoot, { recursive: true, force: true });
fs.mkdirSync(bundledRuntime, { recursive: true });

for (const entry of fs.readdirSync(zscSrc, { withFileTypes: true })) {
  if (entry.isFile() && entry.name.endsWith(".py")) {
    fs.copyFileSync(path.join(zscSrc, entry.name), path.join(bundledZsc, entry.name));
  }
}

const runtimeSrc = path.join(zscSrc, "lean_runtime");
for (const entry of fs.readdirSync(runtimeSrc, { withFileTypes: true })) {
  if (entry.isFile()) {
    fs.copyFileSync(path.join(runtimeSrc, entry.name), path.join(bundledRuntime, entry.name));
  }
}

fs.copyFileSync(path.join(extDir, "lsp_tokens.zs"), path.join(bundledRoot, "lsp_tokens.zs"));
