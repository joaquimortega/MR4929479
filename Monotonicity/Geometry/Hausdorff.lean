/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.Hausdorff

/-!
# Frozen charts, and the volume as a Hausdorff measure

Near each point a Riemannian manifold has charts with values in a Euclidean space that change the
Riemannian distance by a factor as close to `1` as we want. The Riemannian volume is the normalized
`n`-dimensional Hausdorff measure of the Riemannian distance.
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

/-- **Frozen charts.** For `r > 1`, every point `p` has a smooth chart `φ` with values in the
Euclidean space of the same dimension, such that `φ` and its inverse are `r`-Lipschitz for the
Riemannian distance and the gradients of the functions change at most by the factor `r`. -/
theorem exists_frozenChart (p : M) {r : NNReal} (hr : 1 < r) :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))), p ∈ φ.source ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ φ.symm φ.target ∧
      LipschitzOnWith r φ φ.source ∧ LipschitzOnWith r φ.symm φ.target ∧
      ∀ (u : M → ℝ), ∀ x ∈ φ.source, MDifferentiableAt I 𝓘(ℝ) u x →
        ‖mgradient I u x‖ₑ ≤ r * ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ∧
        ‖fderiv ℝ (u ∘ φ.symm) (φ x)‖ₑ ≤ r * ‖mgradient I u x‖ₑ := by
  sorry

variable (I M) in
/-- The Riemannian volume is the normalized `n`-dimensional Hausdorff measure of the Riemannian
distance. -/
theorem riemannianVolume_eq_euclideanHausdorffMeasure :
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    riemannianVolume I M = μHE[finrank ℝ E] := by
  sorry

end Monotonicity
