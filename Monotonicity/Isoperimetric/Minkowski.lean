/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Geometry.Hausdorff

/-!
# The Minkowski content of a smooth boundary

For an open set with compact closure and smooth boundary, the volume of the `ε`-neighbourhood grows
at most like `ε` times the area of the boundary.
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

/-- **The upper Minkowski content of a smooth boundary is at most its area**:
`|A_ε| ≤ |A| + ε r` for small `ε > 0`, for every `r > |∂A|`. -/
theorem HasSmoothBoundary.eventually_thickening_le [Nontrivial E] {A : Set M} (hA : IsOpen A)
    (hAc : IsCompact (closure A)) (hsm : HasSmoothBoundary I A) {r : ℝ≥0∞}
    (hr : hypersurfaceMeasure I M (frontier A) < r) :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    ∀ᶠ ε : ℝ in 𝓝[>] 0, riemannianVolume I M (Metric.thickening ε (closure A)) ≤
      riemannianVolume I M A + ENNReal.ofReal ε * r := by
  sorry

end Monotonicity
