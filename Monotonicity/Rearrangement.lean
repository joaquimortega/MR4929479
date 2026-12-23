/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Crossing

/-!
# Theorem 5.1 as a statement about distribution functions

The local estimate (5.1) with its cases of equality, for a measure on any space and a distribution
function that crosses `ν` at most once. The case of equality for a set `Ω` of full measure is
different for linear `G`: then there is equality for every `u`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u : X → ℝ} {F G ν : ℝ → ℝ} {t₀ : ℝ}

/-- The right-hand side of (5.1): the integral of `G(F(ν⁻¹(s)))` for `0 < s < a`. -/
noncomputable def profileIntegral (F G ν : ℝ → ℝ) (t₀ : ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in massInterval a, ENNReal.ofReal (G (F (Function.invFunOn ν (Iio t₀) s)))

/-- **Theorem 5.1**, the inequality (5.1), for distribution functions. -/
theorem SingleCrossing.setLIntegral_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {Ω : Set X} (hΩ : MeasurableSet Ω) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m ≤ profileIntegral F G ν t₀ (m Ω) := by
  sorry

/-- The right-hand side of (5.1) is finite. -/
theorem IsNormalizedProfile.profileIntegral_lt_top (hF : IsNormalizedProfile F ν t₀)
    (hanti : StrictAntiOn ν (Iio t₀)) {V : ℝ≥0∞} (hbij : BijOn ν (Iio t₀) (massInterval V))
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} (ha : a ≤ V) :
    profileIntegral F G ν t₀ a < ⊤ := by
  sorry

/-- **Theorem 5.1**, the case of equality for `0 < |Ω| < |M|`, for distribution functions. -/
theorem SingleCrossing.setLIntegral_eq_iff (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {Ω : Set X} (hΩ : MeasurableSet Ω) (h0 : m Ω ≠ 0)
    (h1 : m Ω < m univ) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m = profileIntegral F G ν t₀ (m Ω) ↔
      (∀ t < t₀, m.real {x | t ≤ u x} = ν t) ∧
        Ω =ᵐ[m] {x | Function.invFunOn ν (Iio t₀) (m Ω).toReal ≤ u x} := by
  sorry

/-- **Theorem 5.1**, the case of equality for `|Ω| = |M|` and `G` not linear, for distribution
functions. -/
theorem SingleCrossing.setLIntegral_eq_iff_of_measure_eq (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (hlin : ¬ IsLinearOn G (F t₀)) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (h1 : m Ω = m univ) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m = profileIntegral F G ν t₀ (m Ω) ↔
      (∀ t < t₀, m.real {x | t ≤ u x} = ν t) ∧ Ω =ᵐ[m] univ := by
  sorry

/-- For linear `G` and `|Ω| = |M|` there is equality in (5.1) for every `u`, if `Ω` has full
measure. The paper excludes this case by mistake. -/
theorem SingleCrossing.setLIntegral_eq_iff_of_isLinearOn (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (hlin : IsLinearOn G (F t₀)) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (h1 : m Ω = m univ) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m = profileIntegral F G ν t₀ (m Ω) ↔
      Ω =ᵐ[m] univ := by
  sorry

end Monotonicity
