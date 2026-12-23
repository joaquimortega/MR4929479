/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Applications.SU11Model
public import Monotonicity.Applications.Rigidity

/-!
# `SU(1,1)` coherent states

Theorems 4.3 and 5.4 of the paper, for the weighted Bergman spaces of the disc.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {α p : ℝ} {G : ℝ → ℝ} {f : ℂ → ℂ}

/-- The normalization of the functions of the weighted Bergman space. -/
def IsDiscNormalized (α p : ℝ) (f : ℂ → ℂ) : Prop :=
  (α - 1) * ∫ z, discDensity α p f z ∂discMeasure = 1

/-- The coherent states are holomorphic in the disc. -/
theorem differentiableOn_discState (α p : ℝ) {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (discState α p a) (Metric.ball 0 1) := by
  sorry

/-- The coherent states are normalized. -/
theorem isDiscNormalized_discState (hα : 1 < α) (hp : 0 < p) {a : ℂ} (ha : ‖a‖ < 1) :
    IsDiscNormalized α p (discState α p a) := by
  sorry

/-- The pointwise bound for normalized functions. -/
theorem discDensity_le_one (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsDiscNormalized α p f) {z : ℂ} (hz : ‖z‖ < 1) : discDensity α p f z ≤ 1 := by
  sorry

/-- The normalized functions with the distribution function of the coherent states are coherent
states, up to a unimodular factor. -/
theorem exists_eq_discState (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsDiscNormalized α p f)
    (h : ∀ t < 0, discMeasure.real {z | t ≤ discLog α p f z} = Real.exp (-p * t / α) - 1) :
    ∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a z := by
  sorry

/-- **Theorem 4.3.** The integral of `G(|f(z)|ᵖ (1 - |z|²)^α)` for the hyperbolic measure, for
normalized holomorphic functions `f` in the disc, is largest at the coherent states. If `G` is not
linear and the maximum is not `-∞`, they are the only maximizers, up to a unimodular factor. -/
theorem theorem4_3 (hα : 1 < α) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsDiscNormalized α p f) :
    (∀ a : ℂ, ‖a‖ < 1 → extIntegral discMeasure (fun z ↦ G (discDensity α p f z)) ≤
      extIntegral discMeasure (fun z ↦ G (discDensity α p (discState α p a) z))) ∧
    (¬ IsLinearOn G 1 → ∀ a : ℂ, ‖a‖ < 1 →
      extIntegral discMeasure (fun z ↦ G (discDensity α p f z)) =
        extIntegral discMeasure (fun z ↦ G (discDensity α p (discState α p a) z)) →
      extIntegral discMeasure (fun z ↦ G (discDensity α p f z)) ≠ ⊥ →
      ∃ a' w : ℂ, ‖a'‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a' z) := by
  sorry

/-- **Theorem 5.4.** The local estimate (5.6) for the weighted Bergman space, with the cases of
equality. If `Ω` has full measure and `G` is linear, there is equality for every `f`. -/
theorem theorem5_4 (hα : 1 < α) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 1, 0 < G x)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hnorm : IsDiscNormalized α p f) {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) :
    ∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure ≤
        localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ∧
      (discMeasure Ω ≠ 0 → discMeasure Ω ≠ ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure =
            localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ↔
          (∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a z) ∧
            ∃ t : ℝ, Ω =ᵐ[discMeasure] {z | t ≤ discDensity α p f z})) ∧
      (¬ IsLinearOn G 1 → discMeasure Ω = ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure =
            localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ↔
          (∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a z) ∧
            Ω =ᵐ[discMeasure] univ)) ∧
      (IsLinearOn G 1 → discMeasure Ω = ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure =
            localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ↔
          Ω =ᵐ[discMeasure] univ)) := by
  sorry

end Monotonicity
