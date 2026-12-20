import Lake
open Lake DSL

-- Compatible stable pins, audited on 2026-12-14. Commit the generated manifest.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint" @ "715416859d2daf3c72f943e02f152cfaf83dd6f8"

package «triangular-ginzburg-lean» where
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib TriangularGinzburg where

lean_lib Blueprint where
  roots := #[`Blueprint]

lean_exe blueprint where
  root := `BlueprintMain
  supportInterpreter := true
