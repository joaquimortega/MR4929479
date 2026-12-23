# Formalization of Kulikov, Nicola, Ortega-Cerdà and Tilli, *A monotonicity theorem for subharmonic functions on manifolds* (2025)

A Lean 4 / Mathlib formalization of

> A. Kulikov, F. Nicola, J. Ortega-Cerdà, P. Tilli, *A monotonicity theorem for subharmonic functions on manifolds*, Adv. Math. **479** (2025), 110423. [doi:10.1016/j.aim.2025.110423](https://doi.org/10.1016/j.aim.2025.110423). MR4929479.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `M` be a Riemannian manifold with an isoperimetric inequality `|∂A|² ≥ H(|A|)`, and let `u` be a function with compact superlevel sets and `Δu ≥ -c`. The paper compares the distribution function `μ(t) = |{u ≥ t}|` with the solutions of `g' = -H(g)/(c g)`,
which are the distribution functions of the extremal cases. This gives sharp inequalities for `∫ G(F(u))` and for `∫_Ω G(F(u))`. In the sphere, the plane and the hyperbolic plane they say that coherent states minimize the Wehrl entropy, and all convex functionals of this kind, and that they are the best concentrated states.

## What is proved

All the theorems of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The results that the paper quotes are proved too: the isoperimetric inequalities of the sphere, the plane and the hyperbolic plane, the coarea formula on a manifold, and the comparison theorem for the differential equation. The density of Morse functions and Green's identity are in Tau Ceti.

| Paper | Lean (namespace `Monotonicity`) | File |
|---|---|---|
| Theorem 1.1, Remark 2.1: `μ' ≤ -H(μ)/(c μ)`, absolute continuity | `theorem1_1`; `IsSuperlevelAdmissible.ae_deriv_le`, `IsSuperlevelAdmissible.absolutelyContinuousOnInterval` | `Main.lean`, `Distribution.lean`, `Geometry/Morse.lean` |
| Theorem 1.2: comparison with the solution of (1.3) | `theorem1_2`; `IsSuperlevelAdmissible.exists_isODESolution`, `IsSuperlevelAdmissible.isODESolution_le` | `Main.lean`, `Distribution.lean` |
| Theorem 1.3, Remark 1.4: the inequality (1.6) | `theorem1_3` | `Main.lean` |
| Lemma 3.1 | `IsSuperlevelAdmissible.singleCrossing`, `SingleCrossing.exists_crossing` | `Main.lean`, `Crossing.lean` |
| Isoperimetric inequalities of the three model surfaces | `isoperimetricInequality_sphere`, `isoperimetricInequality_complex`, `isoperimetricInequality_upperHalfPlane` | `Isoperimetric/` |
| Theorem 4.1, (4.1), (4.2), Wehrl entropy: Bloch states | `theorem4_1`, `norm_div_le_blochNorm`, `blochNorm_le_blochNorm`, `wehrl_entropy_bloch` | `Applications/Bloch.lean` |
| Theorem 4.2: Glauber states | `theorem4_2` | `Applications/Glauber.lean` |
| Theorem 4.3: `SU(1,1)` states | `theorem4_3` | `Applications/SU11.lean` |
| The coherent states are normalized and belong to the spaces | `natDegree_blochState_le`, `blochNorm_blochState`, `differentiable_glauberState`, `isGlauberNormalized_glauberState`, `differentiableOn_discState`, `isDiscNormalized_discState` | `Applications/` |
| Theorem 5.1: concentration on a set `Ω` | `theorem5_1` | `Main.lean`, `Rearrangement.lean` |
| Theorems 5.2, 5.3, 5.4 | `theorem5_2`, `theorem5_3`, `theorem5_4` | `Applications/` |

## Statements

- The definitions are in [`Monotonicity/Defs.lean`](Monotonicity/Defs.lean). The statements use Mathlib only: the volume is the `n`-dimensional Hausdorff measure of the Riemannian distance, the length of a boundary is the `(n-1)`-dimensional one, both normalized as in Euclidean space,
  and `Δu` is the trace of the Levi-Civita derivative of the gradient. [`Geometry/Bridge.lean`](Monotonicity/Geometry/Bridge.lean) proves that they are the Riemannian volume and the Laplace–Beltrami operator of Tau Ceti.
- `u` is of class `C²` on an open set `U`, with compact superlevel sets above a level `τ` (`IsSuperlevelAdmissible`). This includes `U = M`, Remark 1.4 (`U = {u > -∞}`) and Remark 2.1.
- **Theorem 1.2 needs dimension at least `2` if `M` is compact**: on a circle the solution of (1.3) can stop to exist (NOTEBOOK 2).
- **In Theorems 5.1–5.4, if `G` is linear and the complement of `Ω` has measure zero there is equality for every `u`**; the paper says that `u` must be extremal (NOTEBOOK 5). The formal statements give the three cases.
- In Theorem 1.3 the function `F` is strictly increasing (NOTEBOOK 3). In Theorem 4.2 uniqueness needs `G` continuous at `1` (NOTEBOOK 7). The constant in (4.5) is `pα/(2π)` (NOTEBOOK 6).
- The integrals of (1.6), (4.4) and (4.6) can be `-∞`: `extIntegral` has values in `[-∞, ∞]`.
- The sphere has radius `1` and the hyperbolic plane has curvature `-1`; the paper divides the areas by `4π`.

## Repository

| Path | Content |
|---|---|
| `Monotonicity/` | the formalization |
| `MonoChallenge.lean`, `MonoSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents, and the report of the quality pass (`QUALITY_PASS.md`) |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build Monotonicity`: no `sorry`, no warning with the Mathlib standard linter set. `#lint`: 0 errors in 544 declarations.
- The 26 main theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 26 theorems ([`comparator/last_run.log`](comparator/last_run.log)): their statements are those of [`MonoChallenge.lean`](MonoChallenge.lean), which imports only Mathlib, and the kernel accepts the proofs.
- The definitions, the statements and the proof documents were reviewed by three independent agents before the implementation, and the final statements by a fourth one ([`reviews/`](reviews)).

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a private library of the same author. A formula for the Laplacian in charts (`Geometry/LaplacianContinuity.lean`) is adapted from the formalization of MR2956935.

```sh
lake exe cache get
lake build Monotonicity
```
