/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs

/-!
# The sub-mean value property with a radial weight

The value of `|f|ᵖ` at the centre is at most its mean for a radial probability density, with
equality only if `f` is constant.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- **Sub-mean value property** for a radial weight on the disc `|z| < R`, where `R ∈ (0, ∞]`. -/
theorem ofReal_norm_rpow_le_lintegral {R : ℝ≥0∞} {f : ℂ → ℂ} {p : ℝ} {ρ : ℝ → ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f {z | ‖z‖ₑ < R}) (hρ : Measurable ρ)
    (hone : ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (ρ ‖z‖) = 1) :
    ENNReal.ofReal (‖f 0‖ ^ p) ≤
      ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (‖f z‖ ^ p * ρ ‖z‖) := by
  sorry

/-- **Rigidity** in the sub-mean value property: if there is equality and the weight is positive,
`f` is constant. -/
theorem eq_const_of_lintegral_le {R : ℝ≥0∞} {f : ℂ → ℂ} {p : ℝ} {ρ : ℝ → ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f {z | ‖z‖ₑ < R}) (hρ : Measurable ρ)
    (hpos : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r < R → 0 < ρ r)
    (hone : ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (ρ ‖z‖) = 1)
    (hle : ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (‖f z‖ ^ p * ρ ‖z‖) ≤
      ENNReal.ofReal (‖f 0‖ ^ p)) :
    ∀ z : ℂ, ‖z‖ₑ < R → f z = f 0 := by
  sorry

end Monotonicity
