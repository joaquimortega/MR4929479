/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Main
public import Monotonicity.Isoperimetric.Plane
public import Monotonicity.Applications.Exponential
public import Monotonicity.Applications.Rigidity

/-!
# Glauber coherent states

Theorems 4.2 and 5.3 of the paper, for the Bargmann-Fock spaces. The constant in the normalization
is `pα / (2π)`; the paper has `pα / π`, a misprint.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {α p : ℝ} {G : ℝ → ℝ} {f : ℂ → ℂ}

/-- The function `u = log (|f(z)| exp(-α|z|²/2))`. -/
noncomputable def glauberLog (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f z‖ - α / 2 * ‖z‖ ^ 2

/-- The normalization (4.5), with the correct constant. -/
def IsGlauberNormalized (α p : ℝ) (f : ℂ → ℂ) : Prop :=
  p * α / (2 * Real.pi) * ∫ z, glauberDensity α p f z = 1

/-- The coherent states are entire functions. -/
theorem differentiable_glauberState (α : ℝ) (a : ℂ) : Differentiable ℂ (glauberState α a) := by
  sorry

/-- The coherent states are normalized. -/
theorem isGlauberNormalized_glauberState (hα : 0 < α) (hp : 0 < p) (a : ℂ) :
    IsGlauberNormalized α p (glauberState α a) := by
  sorry

/-- The functions of the Bargmann-Fock space, with the weight, tend to `0` at infinity. -/
theorem tendsto_glauberDensity (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hint : Integrable (glauberDensity α p f)) :
    Tendsto (glauberDensity α p f) (cocompact ℂ) (𝓝 0) := by
  sorry

/-- **Theorem 1.2 in the plane**: the distribution function of `log (|f| exp(-α|z|²/2))` crosses
`-2πt/α` at most once. -/
theorem singleCrossing_glauberLog (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) (hint : Integrable (glauberDensity α p f)) :
    SingleCrossing volume (glauberLog α f) (fun t ↦ -2 * Real.pi * t / α) 0 := by
  sorry

/-- The pointwise bound for normalized functions. -/
theorem glauberDensity_le_one (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hnorm : IsGlauberNormalized α p f) (z : ℂ) : glauberDensity α p f z ≤ 1 := by
  sorry

/-- The normalized functions with the distribution function of the coherent states are coherent
states, up to a unimodular factor. -/
theorem exists_eq_glauberState (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hnorm : IsGlauberNormalized α p f)
    (h : ∀ t < 0, volume.real {z | t ≤ glauberLog α f z} = -2 * Real.pi * t / α) :
    ∃ a w : ℂ, ‖w‖ = 1 ∧ ∀ z, f z = w * glauberState α a z := by
  sorry

/-- **Theorem 4.2.** The integral of `G(|f(z) exp(-α|z|²/2)|ᵖ)`, for normalized entire functions
`f`, is largest at the coherent states. If `G` is continuous at `1` and not linear, and the maximum
is not `-∞`, they are the only maximizers, up to a unimodular factor. Without the continuity at `1`
the uniqueness is false. -/
theorem theorem4_2 (hα : 0 < α) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G) (hG0 : G 0 = 0)
    (hf : Differentiable ℂ f) (hnorm : IsGlauberNormalized α p f) :
    (∀ a : ℂ, extIntegral volume (fun z ↦ G (glauberDensity α p f z)) ≤
      extIntegral volume (fun z ↦ G (glauberDensity α p (glauberState α a) z))) ∧
    (ContinuousWithinAt G (Icc 0 1) 1 → ¬ IsLinearOn G 1 → ∀ a : ℂ,
      extIntegral volume (fun z ↦ G (glauberDensity α p f z)) =
        extIntegral volume (fun z ↦ G (glauberDensity α p (glauberState α a) z)) →
      extIntegral volume (fun z ↦ G (glauberDensity α p f z)) ≠ ⊥ →
      ∃ a' w : ℂ, ‖w‖ = 1 ∧ ∀ z, f z = w * glauberState α a' z) := by
  sorry

/-- **Theorem 5.3.** The local estimate (5.5) for the Bargmann-Fock space, with the cases of
equality. If `Ω` has full measure and `G` is linear, there is equality for every `f`. -/
theorem theorem5_3 (hα : 0 < α) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 1, 0 < G x)
    (hf : Differentiable ℂ f) (hnorm : IsGlauberNormalized α p f) {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) :
    ∫⁻ z in Ω, ENNReal.ofReal (G (glauberDensity α p f z)) ≤
        localBound G (fun s ↦ Real.exp (-p * α * s / (2 * Real.pi))) (volume Ω) ∧
      (volume Ω ≠ 0 → volume Ω ≠ ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (glauberDensity α p f z)) =
            localBound G (fun s ↦ Real.exp (-p * α * s / (2 * Real.pi))) (volume Ω) ↔
          (∃ a w : ℂ, ‖w‖ = 1 ∧ ∀ z, f z = w * glauberState α a z) ∧
            ∃ t : ℝ, Ω =ᵐ[volume] {z | t ≤ glauberDensity α p f z})) ∧
      (¬ IsLinearOn G 1 → volume Ω = ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (glauberDensity α p f z)) =
            localBound G (fun s ↦ Real.exp (-p * α * s / (2 * Real.pi))) (volume Ω) ↔
          (∃ a w : ℂ, ‖w‖ = 1 ∧ ∀ z, f z = w * glauberState α a z) ∧ Ω =ᵐ[volume] univ)) ∧
      (IsLinearOn G 1 → volume Ω = ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (glauberDensity α p f z)) =
            localBound G (fun s ↦ Real.exp (-p * α * s / (2 * Real.pi))) (volume Ω) ↔
          Ω =ᵐ[volume] univ)) := by
  sorry

end Monotonicity
