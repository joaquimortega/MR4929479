/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Applications.BlochModel
public import Monotonicity.Applications.Rigidity

/-!
# Bloch coherent states

Theorems 4.1 and 5.2 of the paper, the contractive inequality (4.2) and the Wehrl entropy bound,
with their cases of equality.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {j : ℕ} {p : ℝ} {G : ℝ → ℝ} {f : Polynomial ℂ}

/-- The (quasi-)norm of `𝒫ⱼ`. -/
noncomputable def blochNorm (j : ℕ) (p : ℝ) (f : Polynomial ℂ) : ℝ :=
  ((p * j / 2 + 1) * ∫ z, blochDensity j p f z ∂sphericalMeasure) ^ p⁻¹

/-- The coherent states belong to `𝒫ⱼ`. -/
theorem natDegree_blochState_le (j : ℕ) (α β : ℂ) : (blochState j α β).natDegree ≤ j := by
  sorry

/-- The coherent states have norm `1`. -/
theorem blochNorm_blochState (hp : 0 < p) {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    blochNorm j p (blochState j α β) = 1 := by
  sorry

/-- The bound (4.1). -/
theorem norm_div_le_blochNorm (hp : 0 < p) (hf : f.natDegree ≤ j) (z : ℂ) :
    ‖f.eval z‖ / (1 + ‖z‖ ^ 2) ^ ((j : ℝ) / 2) ≤ blochNorm j p f := by
  sorry

/-- The functions of norm `1` with the distribution function of the coherent states are coherent
states. -/
theorem exists_eq_blochState (hj : j ≠ 0) (hp : 0 < p) (hf : f.natDegree ≤ j)
    (hnorm : blochNorm j p f = 1)
    (h : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} = 1 - Real.exp (2 * t / j)) :
    ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = blochState j α β := by
  sorry

/-- **Theorem 4.1.** The integral of `G(|f|ᵖ / (1 + |z|²)^(pj/2))` for the spherical measure, for
`f ∈ 𝒫ⱼ` of norm `1`, is largest at the coherent states. If `G` is not linear, they are the only
maximizers. -/
theorem theorem4_1 (hj : j ≠ 0) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hf : f.natDegree ≤ j)
    (hnorm : blochNorm j p f = 1) :
    (∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
      ∫ z, G (blochDensity j p f z) ∂sphericalMeasure ≤
        ∫ z, G (blochDensity j p (blochState j α β) z) ∂sphericalMeasure) ∧
    (¬ IsLinearOn G 1 → ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
      ∫ z, G (blochDensity j p f z) ∂sphericalMeasure =
        ∫ z, G (blochDensity j p (blochState j α β) z) ∂sphericalMeasure →
      ∃ α' β' : ℂ, ‖α'‖ ^ 2 + ‖β'‖ ^ 2 = 1 ∧ f = blochState j α' β') := by
  sorry

/-- **The contractive inequality (4.2)**, for `0 < p < q`, with the case of equality. -/
theorem blochNorm_le_blochNorm {q : ℝ} (hj : j ≠ 0) (hp : 0 < p) (hpq : p < q)
    (hf : f.natDegree ≤ j) :
    blochNorm j q f ≤ blochNorm j p f ∧ (blochNorm j q f = blochNorm j p f ↔
      ∃ c α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = Polynomial.C c * blochState j α β) := by
  sorry

/-- **The generalized Wehrl conjecture** for `SU(2)`, with the case of equality: the entropy of a
function of norm `1` is at least `j / (j + 1)`. -/
theorem wehrl_entropy_bloch (hj : j ≠ 0) (hf : f.natDegree ≤ j) (hnorm : blochNorm j 2 f = 1) :
    (j : ℝ) / (j + 1) ≤
      -(j + 1) * ∫ z, blochDensity j 2 f z * Real.log (blochDensity j 2 f z) ∂sphericalMeasure ∧
    ((j : ℝ) / (j + 1) =
      -(j + 1) * ∫ z, blochDensity j 2 f z * Real.log (blochDensity j 2 f z) ∂sphericalMeasure ↔
      ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = blochState j α β) := by
  sorry

/-- **Theorem 5.2.** The local estimate (5.4) for `𝒫ⱼ`, with the cases of equality. If `m(Ω) = 1`
and `G` is linear, there is equality for every `f`. -/
theorem theorem5_2 (hj : j ≠ 0) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 1, 0 < G x)
    (hf : f.natDegree ≤ j) (hnorm : blochNorm j p f = 1) {Ω : Set ℂ} (hΩ : MeasurableSet Ω) :
    ∫⁻ z in Ω, ENNReal.ofReal (G (blochDensity j p f z)) ∂sphericalMeasure ≤
        localBound G (fun s ↦ (1 - s) ^ (p * j / 2)) (sphericalMeasure Ω) ∧
      (sphericalMeasure Ω ≠ 0 → (¬ IsLinearOn G 1 ∨ sphericalMeasure Ω < 1) →
        (∫⁻ z in Ω, ENNReal.ofReal (G (blochDensity j p f z)) ∂sphericalMeasure =
            localBound G (fun s ↦ (1 - s) ^ (p * j / 2)) (sphericalMeasure Ω) ↔
          (∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = blochState j α β) ∧
            ∃ t : ℝ, Ω =ᵐ[sphericalMeasure] {z | t ≤ blochDensity j p f z})) ∧
      (IsLinearOn G 1 → sphericalMeasure Ω = 1 →
        ∫⁻ z in Ω, ENNReal.ofReal (G (blochDensity j p f z)) ∂sphericalMeasure =
          localBound G (fun s ↦ (1 - s) ^ (p * j / 2)) (sphericalMeasure Ω)) := by
  sorry

end Monotonicity
