# RudinDiag — a Lean formalization of Rudin's diagonal restriction contractivity

Lean 4 / Mathlib formalization of

> O. F. Brevig, J. Gómez-Serrano, J. Ortega-Cerdà, K. Seip,
> *Contractivity of Rudin's diagonal restriction operator for `H^p` of the polydisc*
> (source: [`paper/rudinfinal.tex`](paper/rudinfinal.tex)).

* Toolchain: Lean `v4.33.0`, Mathlib tag `v4.33.0` (`db584cd6`).
* Blueprint (module-by-module proofs, dependencies and Lean statements):
  [`blueprint/README.md`](blueprint/README.md).
* Notebook of corrections, clarifications and simplifications found while formalizing:
  [`notebook/formalization-notebook.md`](notebook/formalization-notebook.md).
* Independent reviews: [`reviews/`](reviews/).

## Build

```sh
lake exe cache get   # Mathlib build cache
lake build
```

`scripts/check_file.sh RudinDiag/Foo.lean` elaborates one module (hiding `sorry` warnings).
`scripts/checks/` contains the exact symbolic (`sympy`) and numerical checks of the paper's
identities that were run before formalizing them.
