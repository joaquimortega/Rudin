import Lake
open Lake DSL

package rudinDiag where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header.license, "No project-wide license has been specified."⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "a7bad5ae42e320dcf36ebf887120108d5239c727"

@[default_target]
lean_lib RudinDiag where
  leanOptions := #[⟨`warningAsError, false⟩]

-- Generated single-file sources for Comparator (`scripts/export/build_standalone.py`);
-- not part of the default build.
lean_lib RudinDiagSolution where
  srcDir := "standalone"

lean_lib RudinDiagChallenge where
  srcDir := "standalone"
