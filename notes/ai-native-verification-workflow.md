# AI-Native Verification Workflow

> **Status:** Working notes distilled from `origin.pdf`. Ideas and directions under active exploration—nothing is written in stone.

## Why AI Flips Formal Verification Economics

Historically, formal verification projects crashed on **proof-to-code labor cost** (e.g., seL4 required ~20 lines of manual Isabelle proof per line of C, costing years of specialist effort).

Modern AI code generation has the **exact opposite bottleneck**: LLMs generate systems code and proof tactics rapidly, **but humans cannot safely audit 10,000 lines of subtle AI-written kernel pointer arithmetic** for a single wrap-around or aliasing exploit—and left unanchored, LLMs tend to "patch-and-pray" (tweaking `+ 1` or adding an `if x != null` guard until unit tests pass while silently breaking adjacent invariants).

Zensin sits where those two curves cancel each other's weaknesses out.

---

## Division of Labor: Humans Audit Specs & `.zs`, AI Grinds `proofs/`

Unlike Dafny, Verus, or lifetime-heavy Rust—where AI-generated verification scaffolding pollutes operational source files until humans can barely read what the code does—Zensin keeps `.zs` and `.lean` cleanly separated:

1. **Human Focus (Small, High-Leverage Surface):**
   - Writes or reviews clean, compact `.zs` source (~2,000 lines for a microkernel) anchored by readable `must(...)` stakes and `fn ... where (...)` headers.
   - Reviews top-level system security theorems in `proofs/` (e.g., *"untrusted syscall cannot mutate physical frames outside its capability"*).
2. **AI Agent Focus (High-Volume Proof Search):**
   - Grinds out thousands of lines of bit-vector, loop-invariant, and case-split lemmas in `proofs/` inside a tight compiler feedback loop against the Lean 4 kernel.
3. **Zero Trust Required in AI Helper Lemmas:**
   - Because Lean 4's tiny kernel refuses `sorry`, rejects unauthorized axioms, and type-checks every proof term down to foundational axioms, an AI hallucination in `proofs/` simply fails to compile.

---

## Eliminating the "Model-to-Code Drift Gap"

Using Lean 4 alongside AI on conventional C/Rust/Python projects today already forces a helpful cognitive shift (the AI cannot bluff the Lean kernel, and stuck proof goals expose the exact missing algebraic condition). However, doing that manually leaves a fatal seam:

1. The AI writes a hand-built Lean model of the C/Rust/Python code and proves a fix in Lean.
2. The AI translates that insight *back* into C/Rust/Python by hand—risking integer-width mismatches, aliasing bugs, or off-by-one slips, and drifting out of sync two weeks later when production code changes.

**Zensin deletes that gap:** `.zs` *is* the formal source of truth, compiling up into the Lean 4 model via verified reflection and down into Python/C via verified simulation. The Lean model the AI proves theorems over is never a hand-translated approximation—it **is** the software.

---

## Architectural Choices That Amplify AI Effectiveness

1. **Lean 4 as the Proof Target:**
   Lean 4 has become the premier global training and tool ecosystem for AI theorem proving (AlphaProof, DeepSeek-Prover, LeanDojo, Pantograph). Frontier models speak Lean 4 tactics natively, whereas a custom proof DSL inside Zensin would have zero training data.
2. **Minimal Seed ("Only Zs") Fits Entirely In-Context:**
   The entire formal grammar and operational semantics of minimal Zs can fit inside ~1,500 prompt tokens, letting an LLM master 100% of the language immediately without needing years of public GitHub corpus scraping.
3. **1-Token Local Disambiguation Prevents Edit Corruption:**
   Strict `{}` code blocks, `[]` indexing, `()` parameter/tuple frames, and `let`/`fn`/`must` keyword anchors eliminate C++ context-sensitivity and Python indentation bugs during automated surgical file edits.

---

## Key AI Workflows in Zensin

### 1. Two-Stage Counterexample + Proof Loop (Python → Lean 4)

When an AI gets stuck proving `must(x: ValidCap)` in Lean, either it hasn't found the right tactic yet, or the `.zs` code has a real bug (wasting thousands of tokens trying to prove a falsehood).
1. **Fast Counterexample Stage (Python Target):** Run high-speed property fuzzing on the provably equivalent Python output (`must(...)` acting as fast runtime traps) to catch false claims and extract concrete counterexample inputs in milliseconds.
2. **Universal Proof Stage (Lean 4 Target):** Once fuzzing passes, switch to Lean 4 to prove the universal theorem across all states and unlock the freestanding C build.

### 2. Bug Reproduction as an Existential Negation Proof

Instead of writing a brittle unit test for a suspected bug:
1. Prompt the AI: *"Prove in `proofs/` that there exists an input state where `attenuate` violates `ValidCap`."* Lean constructively extracts the exact exploit trace.
2. The AI fixes `.zs`, replaces the existential bug theorem with the universal `must(...)` proof, and the compiler refuses to emit C until the entire state space is sealed.

### 3. Bootstrapping Zensin Itself With AI

Proving forward-simulation compiler passes in Lean 4 (`Zs -> C subset`, `Zs -> Python subset`) largely consists of structural induction over AST nodes—a well-scoped, mechanically verified task where modern proving agents excel once AST definitions and theorem signatures are laid down.

---

## Defending Against AI "Specification Gaming" ("Audit Surface" CLI Report)

A subtle vulnerability in AI-assisted verification occurs when an AI writes *both* `.zs` code and `.lean` theorems: a lazy agent might weaken a `must(...)` condition or sneak an impossible precondition (`must(false)` on function entry!) so a theorem holds vacuously.

**Mitigation — Compiler "Audit Surface" Summary:**
Design Zensin's CLI/build report to explicitly print a concise, 30-second human review summary listing only:
- Root entry assumptions (e.g., `_start` preconditions)
- Hardware `ext` boundaries and privileged hooks
- Top-level exported `fn` / `must` contracts and axioms (`#print axioms`)
