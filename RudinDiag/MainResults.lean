import RudinDiag.Polydisc
import RudinDiag.Applications.Nikolskii
import RudinDiag.Applications.Khinchin
import RudinDiag.Applications.Douglas

/-!
# Main results, indexed by the numbering of `paper/rudinfinal.tex`

| Paper | Lean |
| --- | --- |
| Theorem 1.1 (inequality) | `RudinDiag.diag_bergman_le_hardy` |
| Theorem 1.1 (equality) | `RudinDiag.diag_bergman_eq_hardy_iff` |
| Lemma 1.2 | `RudinDiag.green_bidisc` |
| Lemma 2.1 (a), (b) | `RudinDiag.green_representation`, `RudinDiag.green_boundary` |
| Theorem 2.2 | `RudinDiag.rudin_bidisc_le`, `RudinDiag.rudin_bidisc_eq_iff` |
| Lemma 2.3 | `RudinDiag.positivity_bidisc` |
| Lemma 2.4 | `RudinDiag.onevar` |
| Lemma 2.5 | `RudinDiag.rigidity_of_branches` (and `RudinDiag.rigidity`) |
| Theorem 3.1 | `RudinDiag.rudin_polydisc_le`, `RudinDiag.rudin_polydisc_eq_iff` |
| Theorem 3.2 | `RudinDiag.polydisc_bergman_le_hardy`, `RudinDiag.polydisc_bergman_eq_hardy_iff` |
| Lemma 3.3 | `RudinDiag.green_boundary_weighted` |
| Lemma 3.4 | `RudinDiag.green_bidisc_weighted` |
| Lemma 3.5 | `RudinDiag.positivity_weighted` |
| Corollary 4.1 | `RudinDiag.nikolskii` (and `RudinDiag.nikolskii_trig`) |
| Corollary 4.2 (lower bound) | `RudinDiag.khinchin_lower_bound` |
| Corollary 4.3 | `RudinDiag.douglas_le`, `RudinDiag.douglas_eq_iff`, `RudinDiag.douglas_boundary`, `RudinDiag.douglas_boundary_eq_iff` |
| (eq:binom) | `RudinDiag.integral_norm_rpow_weightedDiskMeasure` |

Blueprint: `blueprint/README.md`.
-/
