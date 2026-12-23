/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs

/-!
# Theorem 1.3 as a statement about distribution functions

The geometry enters in Theorem 1.3 only through a comparison of the distribution function
`μ(t) = m {u ≥ t}` with the solution `ν` of (1.3): if `μ ≥ ν` at some point, then `μ ≥ ν` before it,
and the same with strict inequalities. Here `m` is a measure on any space. This file has Lemma 3.1
and Theorem 1.3 in this form.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u : X → ℝ} {F G ν : ℝ → ℝ} {t₀ : ℝ}

/-- For an integrable function `extIntegral` is the Bochner integral. -/
theorem extIntegral_eq_integral {f : X → ℝ} (hf : Integrable f m) :
    extIntegral m f = ((∫ x, f x ∂m : ℝ) : EReal) := by
  sorry

/-- `extIntegral` depends only on the values almost everywhere. -/
theorem extIntegral_congr_ae {f g : X → ℝ} (h : f =ᵐ[m] g) :
    extIntegral m f = extIntegral m g := by
  sorry

/-- The distribution function `μ(t) = m {u ≥ t}` crosses `ν` at most once on `(-∞, t₀)`. -/
structure SingleCrossing (m : Measure X) (u : X → ℝ) (ν : ℝ → ℝ) (t₀ : ℝ) : Prop where
  aemeasurable : AEMeasurable u m
  lt_top : ∀ t : ℝ, m {x | t ≤ u x} < ⊤
  le_of_le : ∀ ⦃s t : ℝ⦄, s < t → t < t₀ → ν t ≤ m.real {x | t ≤ u x} →
    ν s ≤ m.real {x | s ≤ u x}
  lt_of_lt : ∀ ⦃s t : ℝ⦄, s < t → t < t₀ → ν t < m.real {x | t ≤ u x} →
    ν s < m.real {x | s ≤ u x}

/-- The function `F` of Theorem 1.3, and the solution `ν` of (1.3) with its normalization. -/
structure IsNormalizedProfile (F ν : ℝ → ℝ) (t₀ : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  strictMono : StrictMono F
  tendsto_atBot : Tendsto F atBot (𝓝 0)
  continuousOn : ContinuousOn ν (Iio t₀)
  pos : ∀ t < t₀, 0 < ν t
  tendsto_nhdsLT : Tendsto ν (𝓝[<] t₀) (𝓝 0)
  integral_eq_one : ∫ t in Iio t₀, deriv F t * ν t = 1

/-- **Lemma 3.1.** If `μ ≠ ν` at some point, there is `t₁ < t₀` with `μ ≥ ν` on `(-∞, t₁]` and
`μ < ν` on `(t₁, t₀)`; moreover `μ > ν` near `-∞`. -/
theorem SingleCrossing.exists_crossing (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hne : ∃ t < t₀, m.real {x | t ≤ u x} ≠ ν t) :
    ∃ t₁ < t₀, (∀ t ≤ t₁, ν t ≤ m.real {x | t ≤ u x}) ∧
      (∀ t, t₁ < t → t < t₀ → m.real {x | t ≤ u x} < ν t) ∧
      ∃ t₂ ≤ t₁, ∀ t < t₂, ν t < m.real {x | t ≤ u x} := by
  sorry

/-- **Lemma 3.1**, last part: `μ(t) = 0` for `t ≥ t₀`. -/
theorem SingleCrossing.measure_eq_zero (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1) :
    m {x | t₀ ≤ u x} = 0 := by
  sorry

/-- If `μ = ν`, the two sides of (1.6) are equal. -/
theorem extIntegral_eq_of_measure_eq (hu : AEMeasurable u m) (hF : IsNormalizedProfile F ν t₀)
    (heq : ∀ t < t₀, m {x | t ≤ u x} = ENNReal.ofReal (ν t))
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (F (u x))) =
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) := by
  sorry

/-- **Theorem 1.3**, the inequality (1.6), for distribution functions. -/
theorem SingleCrossing.extIntegral_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (F (u x))) ≤
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) := by
  sorry

/-- **Theorem 1.3**, the case of equality in (1.6), for distribution functions. -/
theorem SingleCrossing.eq_of_extIntegral_eq (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hlin : ¬ IsLinearOn G (F t₀))
    (heq : extIntegral m (fun x ↦ G (F (u x))) =
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t))
    (hbot : extIntegral m (fun x ↦ G (F (u x))) ≠ ⊥) :
    ∀ t < t₀, m.real {x | t ≤ u x} = ν t := by
  sorry

/-- The two sides of (1.6) are never `+∞`. -/
theorem SingleCrossing.extIntegral_ne_top (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (F (u x))) ≠ ⊤ ∧
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) ≠ ⊤ := by
  sorry

end Monotonicity
