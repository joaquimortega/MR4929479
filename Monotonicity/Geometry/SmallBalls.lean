/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Geometry.Hausdorff

/-!
# The function `H` near the total volume of a compact manifold

On a compact manifold of dimension at least `2`, the complements of small balls show that
`H(x) ≤ C (|M| - x)` near `|M|`. So the solutions of (1.3) do not reach the value `|M|`.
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

/-- On a compact manifold of dimension at least `2`, `H(x) ≤ C (|M| - x)` for `x` near `|M|`. -/
theorem IsoperimetricInequality.exists_le_mul_sub [CompactSpace M] [Nonempty M]
    (hdim : 2 ≤ finrank ℝ E) {h : ℝ → ℝ} (hiso : IsoperimetricInequality I M h) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ massInterval (riemannianVolume I M univ),
      (riemannianVolume I M univ).toReal - δ < x →
      h x ≤ C * ((riemannianVolume I M univ).toReal - x) := by
  sorry

end Monotonicity
