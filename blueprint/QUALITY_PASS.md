# Quality pass (Tau Ceti filters)

2026-12-23, by four agents that had not written the proofs, one for each group of modules, and a last step by the coordinator for the lemmas shared between groups. The instructions are in `GUIDE_quality.md`. The definitions and the statements of the main theorems were not edited.

## Mechanical checks on the final tree
* `lake build Monotonicity`: no warning with the Mathlib standard linter set; no `set_option linter`, `nolint`, `sorry`, `native_decide`.
* `#lint in Monotonicity`: 0 errors in 544 declarations with 14 linters (three unused `[Nontrivial E]` were found and removed).
* `#print axioms`: the 26 theorems of `comparator/config.json` use only `propext`, `Classical.choice`, `Quot.sound`.
* `scripts/check_constants.sh`: 102 constants, 26 main theorems, 0 different.

## Q1–Q6
* **Q1, library duplicates: changed.** Lemmas of Mathlib and Tau Ceti replace hand proofs: derivative of the norm, determinant of a complex multiplication, integrals of powers, null finite sets, composition of an absolutely continuous function with a Lipschitz one, the image of a set by a Lipschitz map for the normalized Hausdorff measure, the area of the sphere, the isometry
  `z ↦ -z̄` of the half-plane. Kept: the formula of the Laplacian in a chart (the one of Tau Ceti has the Riemannian Hessian), the continuity of the gradient of a function on an open set. The search was by name and keyword; `exact?` was not used systematically.
* **Q2, project duplicates: changed.** One copy of the lemmas on the primitive of `y/H(y)`, on the right derivative of a convex function, on Möbius maps and densities, on extensions of `C²` functions, on reflections and neighbourhoods of discs in the three geometries. Left: `Glauber` and `SU11` have parallel arguments for "the maximum of the density is 1" and for the threshold in Theorems 5.3 and 5.4.
* **Q3, hypotheses and imports: changed.** Unused hypotheses, `have`s, instances and lemmas removed. Some direct imports that are redundant by transitivity remain.
* **Q4, proofs: changed.** Non-terminal `simp`s replaced; no proof has more than 100 lines, no file more than 1500.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included. The module docstrings describe the final proofs and the deviations from the paper.
* **Q6, candidates for a common library**: below.

## Candidates for the library
General lemmas; (p) marks private ones. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was only checked by name and keyword.

| Name | File | Statement |
|---|---|---|
| `exists_frozenChart` | `Geometry/Hausdorff` | near each point of a Riemannian manifold there is a chart that is `r`-bi-Lipschitz and changes gradients by a factor at most `r`, for every `r > 1` |
| `riemannianVolume_eq_euclideanHausdorffMeasure` | `Geometry/Hausdorff` | the Riemannian volume is the normalized `n`-dimensional Hausdorff measure of the Riemannian distance |
| `lintegral_mul_enorm_mgradient_eq`, `aemeasurable_lintegral_level` | `Geometry/Coarea` | coarea formula on a manifold, on an open set without critical points; measurability of the level integrals |
| `setLIntegral_le_mul_comp` | `Geometry/Coarea` | change of variables inequality for a Lipschitz map and Hausdorff measures |
| `riemannianBundle_ext` | `Geometry/Bridge` | a Riemannian structure on a bundle is determined by its inner products |
| `IsMorseC2On.countable_setOf_mfderiv_eq_zero` | `Geometry/Morse` | a Morse function of class `C²` has countably many critical points |
| `exists_contMDiff_eventuallyEq` | `Geometry/Morse` | a `C²` function on an open set agrees near a compact subset with a global `C²` function |
| `eventually_nhds_zero_abs_laplaceBeltrami_lt`, `exists_laplaceBeltrami_chart` (p) | `Geometry/LaplacianContinuity` | the Laplacian on a compact set is continuous in the weak Whitney `C²` topology; its formula in a chart |
| `HasSmoothBoundary.eventually_thickening_le` | `Isoperimetric/Minkowski` | the upper Minkowski content of a smooth boundary is at most its area |
| `exists_lipschitz_graph`, `volume_slab_above_graph` | `Isoperimetric/Minkowski/Euclidean` | near a regular zero `{f < 0}` lies below an `η`-Lipschitz graph; volume of a slab above a graph |
| `measure_thickening_ball_le` | `Isoperimetric/Polarization` | in a space with enough reflections balls have the smallest neighbourhoods among compact sets of given measure (two-point symmetrization) |
| `isUnifLocDoublingMeasure_of_ball_three_mul`, `ball_add_subset_thickening_of_segments` | `Isoperimetric/Polarization` | locally doubling measures; `ball o (r+ε) ⊆ thickening ε (ball o r)` |
| `thickening_ofRiemannianMetric` | `Isoperimetric/Thickening` | neighbourhoods for the Riemannian distance |
| `riemannianVolume_sphere_cap`, `riemannianVolume_upperHalfPlane_ball` | `Isoperimetric/SphereArea`, `HyperbolicArea` | areas `2π(1 - cos r)` and `2π(cosh r - 1)` of the discs |
| `isoperimetricInequality_sphere`, `_complex`, `_upperHalfPlane` | `Isoperimetric/` | the isoperimetric inequalities of the three model surfaces |
| `SingleCrossing.*`, `lintegral_ofReal_comp_eq_of_hasDerivAt` | `Crossing` | functionals of two distribution functions that cross once; layer cake formula for `F(u)` |
| `eq_const_of_lintegral_le` | `Applications/Rigidity` | equality in the sub-mean value inequality of `|f|ᵖ` for a radial weight |
| `measurePreserving_blochMoebius`, `integral_comp_norm_sq_sphericalMeasure` | `Applications/BlochModel` | `SU(2)` preserves the spherical measure on `ℂ`; radial integrals |
| `iteratedFDeriv_two_eq_of_line`, `hasDerivAt_log_norm` | `Applications/BlochModel` | second derivatives along lines; `(log‖g‖)' = Re(g'/g)` |
