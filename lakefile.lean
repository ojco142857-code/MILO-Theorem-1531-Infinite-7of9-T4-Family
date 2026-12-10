import Lake
open Lake DSL

package «Teorema1531InfinitudFamilia7de9T4» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib «Teorema1531InfinitudFamilia7de9T4Verificado» where
  roots := #[`Teorema1531InfinitudFamilia7de9T4, `Teorema1531InfinitudFamilia7de9T4Verificado]
