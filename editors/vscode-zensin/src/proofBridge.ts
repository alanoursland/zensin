import * as vscode from "vscode";
import { LanguageClient } from "vscode-languageclient/node";

export interface ProofJumpTarget {
  targetUri: string;
  line: number;
  character: number;
  symbol: string;
}

export interface SyncProofResult {
  moduleName: string;
  specUri: string;
  gateUri?: string;
  proofsUri: string;
  addedObligations: string[];
  prunedObligations: string[];
  line?: number;
}

export async function switchSourceAndProof(
  client: LanguageClient,
  argUri?: string,
  argLine?: number,
  argChar?: number
): Promise<void> {
  const editor = vscode.window.activeTextEditor;
  const uri = argUri ?? editor?.document.uri.toString();
  if (!uri) {
    return;
  }
  const line = argLine ?? editor?.selection.active.line ?? 0;
  const character = argChar ?? editor?.selection.active.character ?? 0;

  const target = await client.sendRequest<ProofJumpTarget | null>(
    "zensin/switchSourceProof",
    { uri, line, character }
  );
  if (!target) {
    vscode.window.showInformationMessage(
      "Zensin: No companion .zs or Lean proof/gate file resolved for this buffer."
    );
    return;
  }

  const doc = await vscode.workspace.openTextDocument(vscode.Uri.parse(target.targetUri));
  const pos = new vscode.Position(target.line, target.character);
  const shown = await vscode.window.showTextDocument(doc, {
    selection: new vscode.Range(pos, pos),
    preserveFocus: false
  });
  shown.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenter);
}

export async function syncCompanionProofStubs(
  client: LanguageClient,
  argUri?: string
): Promise<void> {
  const uri = argUri ?? vscode.window.activeTextEditor?.document.uri.toString();
  if (!uri) {
    return;
  }
  const res = await client.sendRequest<SyncProofResult>("zensin/syncProofStubs", { uri });
  vscode.window.showInformationMessage(
    `Zensin: Prepared proofs/${res.moduleName}.lean & build/lean/Gen/${res.moduleName}.lean.`
  );
  const doc = await vscode.workspace.openTextDocument(vscode.Uri.parse(res.proofsUri));
  const pos = new vscode.Position(res.line ?? 0, 0);
  await vscode.window.showTextDocument(doc, {
    viewColumn: vscode.ViewColumn.Beside,
    selection: new vscode.Range(pos, pos)
  });
}

export async function extractObligationOverride(
  client: LanguageClient,
  argUri?: string,
  obligationId?: string
): Promise<void> {
  const uri = argUri ?? vscode.window.activeTextEditor?.document.uri.toString();
  if (!uri) {
    return;
  }
  const res = await client.sendRequest<SyncProofResult>("zensin/extractObligationOverride", {
    uri,
    obligationId
  });
  const doc = await vscode.workspace.openTextDocument(vscode.Uri.parse(res.proofsUri));
  const pos = new vscode.Position(res.line ?? 0, 0);
  const shown = await vscode.window.showTextDocument(doc, {
    viewColumn: vscode.ViewColumn.Beside,
    selection: new vscode.Range(pos, pos)
  });
  shown.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenter);
}
