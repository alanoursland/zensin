import Lake
open Lake DSL

package «zensin» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Zensin» where
  srcDir := "."
