/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Rearrangement

/-!
# Theorems 1.3 and 5.1 for `F(t) = K exp(p t)`

In the three applications `F(t) = K exp(p t)` and `t₀ = 0`, and the extremal functions have the
distribution function `ν`. This file states Theorems 1.3 and 5.1 in terms of `exp(p u)`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u u₀ : X → ℝ} {G ν : ℝ → ℝ} {K p : ℝ}

/-- A crossing property is transferred to another space with a proportional distribution
function. -/
theorem SingleCrossing.transfer {Y : Type*} [MeasurableSpace Y] {n : Measure Y} {v : Y → ℝ}
    {t₀ k : ℝ} (hk : 0 < k) (hcr : SingleCrossing m u (fun t ↦ k * ν t) t₀) (hv : AEMeasurable v n)
    (h : ∀ t : ℝ, m {x | t ≤ u x} = ENNReal.ofReal k * n {y | t ≤ v y}) :
    SingleCrossing n v ν t₀ := by
  sorry

/-- The pointwise bound: `exp(p u) ≤ 1` almost everywhere. -/
theorem SingleCrossing.ae_exp_le_one (hp : 0 < p) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0)
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1) :
    ∀ᵐ x ∂m, Real.exp (p * u x) ≤ 1 := by
  sorry

/-- Theorem 1.3 for `F(t) = K exp(p t)`: the functional is largest at `u₀`. -/
theorem SingleCrossing.extIntegral_exp_le (hK : 0 < K) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0)
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1) (hu₀ : AEMeasurable u₀ m)
    (h₀ : ∀ t < 0, m {x | t ≤ u₀ x} = ENNReal.ofReal (ν t))
    (hG : ConvexOn ℝ (Icc 0 1) G) (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (Real.exp (p * u x))) ≤
      extIntegral m (fun x ↦ G (Real.exp (p * u₀ x))) := by
  sorry

/-- Theorem 1.3 for `F(t) = K exp(p t)`, the case of equality. -/
theorem SingleCrossing.eq_of_extIntegral_exp_eq (hK : 0 < K) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0)
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1) (hu₀ : AEMeasurable u₀ m)
    (h₀ : ∀ t < 0, m {x | t ≤ u₀ x} = ENNReal.ofReal (ν t))
    (hG : ConvexOn ℝ (Icc 0 1) G) (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0)
    (hlin : ¬ IsLinearOn G 1)
    (heq : extIntegral m (fun x ↦ G (Real.exp (p * u x))) =
      extIntegral m (fun x ↦ G (Real.exp (p * u₀ x))))
    (hbot : extIntegral m (fun x ↦ G (Real.exp (p * u x))) ≠ ⊥) :
    ∀ t < 0, m.real {x | t ≤ u x} = ν t := by
  sorry

/-- The right-hand side of the local estimates: the integral of `G(q(s))` for `0 < s < a`. -/
noncomputable def localBound (G q : ℝ → ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in massInterval a, ENNReal.ofReal (G (q s))

/-- Theorem 5.1 for `F(t) = K exp(p t)`, where `q(ν(t)) = exp(p t)`: the inequality and the cases of
equality. -/
theorem SingleCrossing.setLIntegral_exp_le (hK : 0 < K) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0) (hanti : StrictAntiOn ν (Iio 0))
    (hbij : BijOn ν (Iio 0) (massInterval (m univ))) {q : ℝ → ℝ}
    (hq : ∀ t < 0, q (ν t) = Real.exp (p * t))
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 1) G) (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 1, 0 < G x) {Ω : Set X} (hΩ : MeasurableSet Ω) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m ≤ localBound G q (m Ω) ∧
      (m Ω ≠ 0 → m Ω < m univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m = localBound G q (m Ω) ↔
          (∀ t < 0, m.real {x | t ≤ u x} = ν t) ∧
            Ω =ᵐ[m] {x | q (m Ω).toReal ≤ Real.exp (p * u x)})) ∧
      (¬ IsLinearOn G 1 → m Ω = m univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m = localBound G q (m Ω) ↔
          (∀ t < 0, m.real {x | t ≤ u x} = ν t) ∧ Ω =ᵐ[m] univ)) ∧
      (IsLinearOn G 1 → m Ω = m univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m = localBound G q (m Ω) ↔
          Ω =ᵐ[m] univ)) := by
  sorry

end Monotonicity
