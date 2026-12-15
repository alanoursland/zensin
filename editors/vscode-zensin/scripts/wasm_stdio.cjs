// WASI Preview 1 stdio host. No preopened directories, arguments or environment.
const { WASI } = require("node:wasi");
const fs = require("node:fs");
const wasi = new WASI({ version: "preview1", returnOnExit: true });
const image = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
const instance = new WebAssembly.Instance(image, { wasi_snapshot_preview1: wasi.wasiImport });
process.exitCode = wasi.start(instance);
