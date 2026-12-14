import * as vscode from "vscode";
import { LanguageClient } from "vscode-languageclient/node";

interface AuditSurfaceResponse {
  status: string;
  uri?: string;
  predicates?: Array<{
    name: string;
    formula: string;
    badge: "ok" | "spec_gaming" | "vacuous";
    line: number;
    character: number;
  }>;
  trustBoundaries?: {
    mems: Array<{ name: string; size: number; elemType: string; line: number; character: number }>;
    extFns: Array<{
      name: string;
      requires: string[];
      hardwareAxioms: string[];
      line: number;
      character: number;
    }>;
  };
  indirectCalls?: Array<{ fnName: string; expr: string; line: number; character: number }>;
  contracts?: Array<{
    name: string;
    obligations: number;
    assumes: string[];
    guarantees: string[];
    vacuousWarning: boolean;
    statusBadge: string;
    line: number;
    character: number;
  }>;
  proofGate?: {
    verified: boolean;
    checked: boolean;
    staleSpec: boolean;
    axiomsUsed: string[];
    kernelError?: string | null;
  };
}

export class AuditNode extends vscode.TreeItem {
  constructor(
    label: string,
    collapsibleState: vscode.TreeItemCollapsibleState,
    public readonly children: AuditNode[] = [],
    description?: string,
    icon?: vscode.ThemeIcon,
    jumpTarget?: { uri: string; line: number; character: number }
  ) {
    super(label, collapsibleState);
    this.description = description;
    this.iconPath = icon;
    if (jumpTarget) {
      this.command = {
        command: "zensin.jumpToLocation",
        title: "Jump to Zensin Declaration",
        arguments: [jumpTarget.uri, jumpTarget.line, jumpTarget.character]
      };
    }
  }
}

export class ZensinAuditTreeProvider implements vscode.TreeDataProvider<AuditNode> {
  private readonly _onDidChangeTreeData = new vscode.EventEmitter<AuditNode | undefined | void>();
  public readonly onDidChangeTreeData = this._onDidChangeTreeData.event;
  private lastZsUri: string | undefined;

  constructor(private readonly getClient: () => LanguageClient | undefined) {}

  public refresh(uri?: string): void {
    if (uri && (uri.endsWith(".zs") || uri.endsWith(".zsg"))) {
      this.lastZsUri = uri;
    }
    this._onDidChangeTreeData.fire();
  }

  public getTreeItem(element: AuditNode): vscode.TreeItem {
    return element;
  }

  public async getChildren(element?: AuditNode): Promise<AuditNode[]> {
    if (element) {
      return element.children;
    }
    const client = this.getClient();
    const activeUri = vscode.window.activeTextEditor?.document.uri.toString();
    if (activeUri && (activeUri.endsWith(".zs") || activeUri.endsWith(".zsg"))) {
      this.lastZsUri = activeUri;
    }
    if (!client || !this.lastZsUri) {
      return [
        new AuditNode(
          "Open a .zs file to inspect its Audit Surface",
          vscode.TreeItemCollapsibleState.None
        )
      ];
    }

    const data = await client.sendRequest<AuditSurfaceResponse>("zensin/auditSurface", {
      uri: this.lastZsUri
    });
    if (!data || data.status !== "ok" || !data.uri) {
      return [
        new AuditNode(
          "Fix syntax/semantic errors to render Audit Surface",
          vscode.TreeItemCollapsibleState.None,
          [],
          undefined,
          new vscode.ThemeIcon("warning")
        )
      ];
    }

    const docUri = data.uri;

    // 1. Specification Predicates
    const predChildren = (data.predicates ?? []).map((p) => {
      const icon =
        p.badge === "ok"
          ? new vscode.ThemeIcon("symbol-boolean")
          : new vscode.ThemeIcon("warning", new vscode.ThemeColor("list.warningForeground"));
      const warnTag =
        p.badge === "spec_gaming"
          ? "⚠ SPEC-GAMING (100% True) "
          : p.badge === "vacuous"
            ? "⚠ VACUOUS (100% False) "
            : "";
      return new AuditNode(
        `pred ${p.name}`,
        vscode.TreeItemCollapsibleState.None,
        [],
        `${warnTag}:= ${p.formula}`,
        icon,
        { uri: docUri, line: p.line, character: p.character }
      );
    });

    // 2. Trust & Hardware Boundaries
    const memNodes = (data.trustBoundaries?.mems ?? []).map(
      (m) =>
        new AuditNode(
          `mem ${m.name}[${m.size}]`,
          vscode.TreeItemCollapsibleState.None,
          [],
          m.elemType,
          new vscode.ThemeIcon("database"),
          { uri: docUri, line: m.line, character: m.character }
        )
    );
    const extNodes = (data.trustBoundaries?.extFns ?? []).map((e) => {
      const sub: AuditNode[] = [];
      if (e.requires.length > 0) {
        sub.push(
          new AuditNode("Requires from Zs", vscode.TreeItemCollapsibleState.None, [], e.requires.join("; "))
        );
      }
      if (e.hardwareAxioms.length > 0) {
        sub.push(
          new AuditNode("Hardware Axiom", vscode.TreeItemCollapsibleState.None, [], e.hardwareAxioms.join("; "))
        );
      }
      return new AuditNode(
        `ext fn ${e.name}`,
        sub.length > 0 ? vscode.TreeItemCollapsibleState.Expanded : vscode.TreeItemCollapsibleState.None,
        sub,
        "CSR / MMIO Boundary",
        new vscode.ThemeIcon("plug"),
        { uri: docUri, line: e.line, character: e.character }
      );
    });
    const trustChildren = [...memNodes, ...extNodes];

    // 3. Dynamic Dispatch
    const indirectChildren =
      (data.indirectCalls ?? []).length === 0
        ? [
            new AuditNode(
              "0 — 100% static call graph",
              vscode.TreeItemCollapsibleState.None,
              [],
              undefined,
              new vscode.ThemeIcon("lock")
            )
          ]
        : (data.indirectCalls ?? []).map(
            (ic) =>
              new AuditNode(
                `${ic.fnName}: ${ic.expr}`,
                vscode.TreeItemCollapsibleState.None,
                [],
                `line ${ic.line + 1}`,
                new vscode.ThemeIcon("call-outgoing"),
                { uri: docUri, line: ic.line, character: ic.character }
              )
          );

    // 4. Function Contracts & Lean 4 Kernel Axiom Footprint
    const contractChildren = (data.contracts ?? []).map((c) => {
      const icon = c.vacuousWarning
        ? new vscode.ThemeIcon("warning", new vscode.ThemeColor("list.warningForeground"))
        : c.statusBadge.startsWith("✓")
          ? new vscode.ThemeIcon("verified-filled", new vscode.ThemeColor("testing.iconPassed"))
          : new vscode.ThemeIcon("symbol-function");
      const desc = (c.vacuousWarning ? "⚠ VACUOUS PRECONDITION | " : "") + c.statusBadge;
      return new AuditNode(
        `fn ${c.name}`,
        vscode.TreeItemCollapsibleState.None,
        [],
        desc,
        icon,
        { uri: docUri, line: c.line, character: c.character }
      );
    });

    const gate = data.proofGate;
    const gateLabel = gate?.verified
      ? "Lean 4 Kernel Verified (LRAT & Axioms Clean)"
      : gate?.staleSpec
        ? "Stale Lean 4 Specification — Sync Required"
        : gate?.checked
          ? "Lean 4 Kernel Proof Gate Failed"
          : "Lean 4 Kernel Gate Not Yet Run (Save to Verify)";
    const gateIcon = gate?.verified
      ? new vscode.ThemeIcon("pass-filled", new vscode.ThemeColor("testing.iconPassed"))
      : new vscode.ThemeIcon("shield");
    const axiomNodes = (gate?.axiomsUsed ?? []).map(
      (ax) => new AuditNode(ax, vscode.TreeItemCollapsibleState.None, [], "kernel axiom")
    );

    return [
      new AuditNode(
        gateLabel,
        axiomNodes.length > 0 ? vscode.TreeItemCollapsibleState.Collapsed : vscode.TreeItemCollapsibleState.None,
        axiomNodes,
        gate?.verified ? `${axiomNodes.length} axioms` : undefined,
        gateIcon
      ),
      new AuditNode(
        `Specification Predicates (${predChildren.length})`,
        vscode.TreeItemCollapsibleState.Expanded,
        predChildren,
        undefined,
        new vscode.ThemeIcon("Checklist")
      ),
      new AuditNode(
        `Trust & Hardware Boundaries (${trustChildren.length})`,
        vscode.TreeItemCollapsibleState.Expanded,
        trustChildren,
        undefined,
        new vscode.ThemeIcon("server-process")
      ),
      new AuditNode(
        `Dynamic Dispatch (${(data.indirectCalls ?? []).length})`,
        vscode.TreeItemCollapsibleState.Collapsed,
        indirectChildren
      ),
      new AuditNode(
        `Function Contracts (${contractChildren.length})`,
        vscode.TreeItemCollapsibleState.Expanded,
        contractChildren
      )
    ];
  }
}
