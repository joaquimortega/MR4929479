/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Isoperimetric.Minkowski
public import Monotonicity.Isoperimetric.Polarization

/-!
# From neighbourhoods to the inequality (1.1)

If the balls have the smallest neighbourhoods and their volume `V(r)` satisfies `V'² = H(V)`, then
the inequality (1.1) holds with the function `H`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **The inequality (1.1) from the comparison of neighbourhoods with balls.** -/
theorem IsoperimetricInequality.of_thickening [Nontrivial E] {h v v' : ℝ → ℝ} {R : ℝ≥0∞}
    (hh : ContDiffOn ℝ 1 h (massInterval (riemannianVolume I M univ)))
    (hpos : ∀ x ∈ massInterval (riemannianVolume I M univ), 0 < h x)
    (hzero : riemannianVolume I M univ ≠ ⊤ → h (riemannianVolume I M univ).toReal = 0)
    (hsurj : ∀ x ∈ massInterval (riemannianVolume I M univ), ∃ r ∈ massInterval R, v r = x)
    (hderiv : ∀ r ∈ massInterval R, HasDerivAt v (v' r) r)
    (hsq : ∀ r ∈ massInterval R, 0 ≤ v' r ∧ v' r ^ 2 = h (v r))
    (hthick : letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      ∀ A : Set M, IsCompact A → ∀ r ∈ massInterval R,
        riemannianVolume I M A = ENNReal.ofReal (v r) →
        ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ENNReal.ofReal (v (r + ε)) ≤ riemannianVolume I M (Metric.thickening ε A)) :
    IsoperimetricInequality I M h := by
  sorry

end Monotonicity
