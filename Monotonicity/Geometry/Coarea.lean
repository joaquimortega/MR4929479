/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Geometry.Hausdorff
public import TauCeti.MeasureTheory.Function.Coarea.Basic

/-!
# The coarea formula on a Riemannian manifold

The coarea formula for a real function of class `C¹` without critical points, from the Euclidean one
in frozen charts.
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

/-- **The coarea formula** on a Riemannian manifold, on an open set without critical points:
`∫_U f |∇u| dVol = ∫ (∫_{U ∩ {u = t}} f dℋⁿ⁻¹) dt`. -/
theorem lintegral_mul_enorm_mgradient_eq [Nontrivial E] {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (hcrit : ∀ x ∈ U, mgradient I u x ≠ 0) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in U, f x * ‖mgradient I u x‖ₑ ∂riemannianVolume I M =
      ∫⁻ t : ℝ, ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M := by
  sorry

/-- The inner integral in the coarea formula is measurable. -/
theorem aemeasurable_lintegral_level [Nontrivial E] {u : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u U) (hcrit : ∀ x ∈ U, mgradient I u x ≠ 0) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    AEMeasurable (fun t : ℝ ↦ ∫⁻ x in U ∩ u ⁻¹' {t}, f x ∂hypersurfaceMeasure I M) volume := by
  sorry

end Monotonicity
