/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Main
public import Monotonicity.Isoperimetric.Hyperbolic
public import Monotonicity.Applications.Exponential
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# The weighted Bergman spaces on the hyperbolic plane

The automorphisms of the disc, and Theorem 1.2 on the hyperbolic plane for the function
`log (|f(z)| (1 - |z|²)^(α/p))`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {α p : ℝ} {f : ℂ → ℂ}

/-- The function `u = log (|f(z)| (1 - |z|²)^(α/p))`. -/
noncomputable def discLog (α p : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f z‖ + α / p * Real.log (1 - ‖z‖ ^ 2)

/-- The automorphism `z ↦ (a - z) / (1 - conj a z)` of the disc preserves the hyperbolic measure. -/
theorem measurePreserving_discInvolution {a : ℂ} (ha : ‖a‖ < 1) :
    MeasurePreserving (fun z : ℂ ↦ (a - z) / (1 - starRingEnd ℂ a * z)) discMeasure
      discMeasure := by
  sorry

/-- The density of `z ↦ f(φ(z)) discState a z` is the density of `f` at `φ(z)`, for the
automorphism `φ(z) = (a - z) / (1 - conj a z)`. -/
theorem discDensity_comp_mul_discState (hp : 0 < p) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discDensity α p (fun z ↦ f ((a - z) / (1 - starRingEnd ℂ a * z)) * discState α p a z) z =
      discDensity α p f ((a - z) / (1 - starRingEnd ℂ a * z)) := by
  sorry

/-- The functions of the Bergman space, with the weight, are small near the boundary of the disc. -/
theorem isCompact_setOf_le_discDensity (hα : 0 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hint : Integrable (discDensity α p f) discMeasure) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z ∈ Metric.ball (0 : ℂ) 1 | ε ≤ discDensity α p f z} := by
  sorry

/-- **Theorem 1.2 on the hyperbolic plane**: the distribution function of
`log (|f| (1 - |z|²)^(α/p))` crosses `exp(-pt/α) - 1` at most once. -/
theorem singleCrossing_discLog (hα : 0 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0)
    (hint : Integrable (discDensity α p f) discMeasure) :
    SingleCrossing discMeasure (discLog α p f) (fun t ↦ Real.exp (-p * t / α) - 1) 0 := by
  sorry

end Monotonicity
