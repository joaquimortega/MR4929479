/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Applications.BlochModel
public import Monotonicity.Applications.Rigidity
import AnalysisToolkit.Complex.Polar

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

/-! ### Integrals of radial functions for the spherical measure -/

/-- The integral of a function of `|z|²` for the spherical measure. -/
private lemma integral_comp_norm_sq_sphericalMeasure (F : ℝ → ℝ) :
    ∫ z, F (‖z‖ ^ 2) ∂sphericalMeasure = ∫ t in Ioi (0 : ℝ), F t / (1 + t) ^ 2 := by
  have h := AnalysisToolkit.integral_comp_norm_sub_sq 0
    (fun t ↦ (Real.pi * (1 + t) ^ 2)⁻¹ * F t)
  simp only [sub_zero] at h
  rw [sphericalMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have e : ∀ z : ℂ, (ENNReal.ofReal (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹).toReal =
      (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ := fun z ↦ ENNReal.toReal_ofReal (by positivity)
  simp only [e, smul_eq_mul]
  rw [h, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have := Real.pi_ne_zero
  simp only [mul_inv]
  field_simp

private lemma integral_one_add_rpow {a : ℝ} (ha : a < -1) :
    ∫ t in Ioi (0 : ℝ), (1 + t) ^ a = -1 / (a + 1) := by
  have ha1 : a + 1 < 0 := by linarith
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (a + 1) / (a + 1)) ((1 + t) ^ a) t := by
    intro t (ht : 0 ≤ t)
    have h := (((hasDerivAt_id t).const_add 1).rpow_const (p := a + 1)
      (Or.inl (by simp only [id_eq]; positivity))).div_const (a + 1)
    refine h.congr_deriv ?_
    simp only [id_eq, one_mul, add_sub_cancel_right]
    rw [mul_div_cancel_left₀ _ ha1.ne]
  have hlim : Tendsto (fun t : ℝ ↦ (1 + t) ^ (a + 1) / (a + 1)) atTop (𝓝 (0 / (a + 1))) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.2 ha1)).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simp only [neg_neg] at h
    exact h.div_const _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun t (ht : 0 < t) ↦ Real.rpow_nonneg (by linarith) _) hlim]
  simp [neg_div]

private lemma blochDensity_one (j : ℕ) (p : ℝ) (z : ℂ) :
    blochDensity j p 1 z = (1 + ‖z‖ ^ 2) ^ (-(p * j / 2)) := by
  have h : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by positivity
  rw [blochDensity, Polynomial.eval_one, norm_one, one_div,
    Real.inv_rpow (Real.rpow_nonneg h _), ← Real.rpow_mul h, Real.rpow_neg h]
  congr 2
  ring

private lemma integral_blochDensity_one (j : ℕ) (hp : 0 < p) :
    ∫ z, blochDensity j p 1 z ∂sphericalMeasure = (p * j / 2 + 1)⁻¹ := by
  have hk : 0 ≤ p * j / 2 := by positivity
  simp_rw [blochDensity_one]
  rw [integral_comp_norm_sq_sphericalMeasure (fun t ↦ (1 + t) ^ (-(p * j / 2))),
    setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ (1 + t) ^ (-(p * j / 2) - 2))
      fun t (ht : 0 < t) ↦ ?_, integral_one_add_rpow (by linarith)]
  · rw [show -(p * j / 2) - 2 + 1 = -(p * j / 2 + 1) by ring, neg_div_neg_eq, one_div]
  · dsimp only
    rw [Real.rpow_sub (by linarith), Real.rpow_two]

/-! ### The densities -/

private lemma continuous_blochDensity (j : ℕ) (hp : 0 < p) (f : Polynomial ℂ) :
    Continuous (blochDensity j p f) := by
  have h : ∀ z : ℂ, (0 : ℝ) < 1 + ‖z‖ ^ 2 := fun z ↦ by positivity
  refine Continuous.rpow_const (Continuous.div f.continuous.norm
    (Continuous.rpow_const (by fun_prop) fun z ↦ Or.inl (h z).ne') fun z ↦ ?_)
    fun _ ↦ Or.inr hp.le
  exact (Real.rpow_pos_of_pos (h z) _).ne'

private lemma blochDensity_nonneg (j : ℕ) (p : ℝ) (f : Polynomial ℂ) (z : ℂ) :
    0 ≤ blochDensity j p f z :=
  Real.rpow_nonneg (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)) _

private lemma blochDensity_eq_rpow (j : ℕ) (p : ℝ) (f : Polynomial ℂ) (z : ℂ) :
    blochDensity j p f z = blochDensity j 1 f z ^ p := by
  simp only [blochDensity, Real.rpow_one]

/-- `|f|` is bounded with the weight, if `deg f ≤ j`. -/
private lemma blochDensity_one_le (hf : f.natDegree ≤ j) (z : ℂ) :
    blochDensity j 1 f z ≤ ∑ k ∈ Finset.range (j + 1), ‖f.coeff k‖ := by
  set A : ℝ := √(1 + ‖z‖ ^ 2)
  have hA1 : 1 ≤ A := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hzA : ‖z‖ ≤ A := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have h1 : (1 + ‖z‖ ^ 2) ^ ((j : ℝ) / 2) = A ^ j := by
    have e : (1 + ‖z‖ ^ 2) = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [e, ← Real.rpow_natCast_mul hA0.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [blochDensity, Real.rpow_one, h1, div_le_iff₀ (pow_pos hA0 _),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k hk ↦ ?_
  rw [norm_mul, norm_pow]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) hzA k).trans
    (pow_le_pow_right₀ hA1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))

private lemma integrable_blochDensity (hp : 0 < p) (hf : f.natDegree ≤ j) :
    Integrable (blochDensity j p f) sphericalMeasure := by
  refine Integrable.of_bound (continuous_blochDensity j hp f).aestronglyMeasurable
    ((∑ k ∈ Finset.range (j + 1), ‖f.coeff k‖) ^ p) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (blochDensity_nonneg _ _ _ _), blochDensity_eq_rpow]
  exact Real.rpow_le_rpow (blochDensity_nonneg _ _ _ _) (blochDensity_one_le hf z) hp.le

private lemma isOpenPosMeasure_sphericalMeasure : sphericalMeasure.IsOpenPosMeasure := by
  refine Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume)
    (withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun z ↦ ?_))
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  positivity

private lemma integral_blochDensity_pos (hp : 0 < p) (hf : f.natDegree ≤ j) (hf0 : f ≠ 0) :
    0 < ∫ z, blochDensity j p f z ∂sphericalMeasure := by
  have := isOpenPosMeasure_sphericalMeasure
  obtain ⟨z, hz⟩ : ∃ z, f.eval z ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (Polynomial.funext fun z ↦ by rw [h z, Polynomial.eval_zero])
  refine integral_pos_of_integrable_nonneg_ne_zero (x := z) (continuous_blochDensity j hp f)
    (integrable_blochDensity hp hf) (blochDensity_nonneg j p f) (ne_of_gt ?_)
  exact Real.rpow_pos_of_pos (div_pos (norm_pos_iff.2 hz)
    (Real.rpow_pos_of_pos (by positivity) _)) _

/-! ### The norm -/

private lemma blochDensity_C_mul (j : ℕ) (p : ℝ) (c : ℂ) (f : Polynomial ℂ) (z : ℂ) :
    blochDensity j p (Polynomial.C c * f) z = ‖c‖ ^ p * blochDensity j p f z := by
  rw [blochDensity, blochDensity, Polynomial.eval_mul, Polynomial.eval_C, norm_mul,
    mul_div_assoc, Real.mul_rpow (norm_nonneg _)
      (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]

private lemma blochNorm_C_mul (j : ℕ) (hp : 0 < p) (c : ℂ) (f : Polynomial ℂ) :
    blochNorm j p (Polynomial.C c * f) = ‖c‖ * blochNorm j p f := by
  have h0 : 0 ≤ (p * j / 2 + 1) * ∫ z, blochDensity j p f z ∂sphericalMeasure :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ blochDensity_nonneg _ _ _ _)
  unfold blochNorm
  simp_rw [blochDensity_C_mul]
  rw [integral_const_mul, mul_left_comm, Real.mul_rpow (by positivity) h0,
    Real.rpow_rpow_inv (norm_nonneg _) hp.ne']

private lemma blochNorm_zero (j : ℕ) (hp : 0 < p) : blochNorm j p 0 = 0 := by
  have h := blochNorm_C_mul j hp 0 0
  rwa [mul_zero, norm_zero, zero_mul] at h

private lemma blochNorm_nonneg (j : ℕ) (hp : 0 < p) (f : Polynomial ℂ) : 0 ≤ blochNorm j p f :=
  Real.rpow_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ blochDensity_nonneg _ _ _ _)) _

private lemma blochNorm_pos (hp : 0 < p) (hf : f.natDegree ≤ j) (hf0 : f ≠ 0) :
    0 < blochNorm j p f :=
  Real.rpow_pos_of_pos (mul_pos (by positivity) (integral_blochDensity_pos hp hf hf0)) _

private lemma integral_of_blochNorm_eq_one (hp : 0 < p) (hnorm : blochNorm j p f = 1) :
    ∫ z, blochDensity j p f z ∂sphericalMeasure = (p * j / 2 + 1)⁻¹ := by
  have h0 : 0 ≤ (p * j / 2 + 1) * ∫ z, blochDensity j p f z ∂sphericalMeasure :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ blochDensity_nonneg _ _ _ _)
  refine eq_inv_of_mul_eq_one_right ?_
  have h := congrArg (· ^ p) hnorm
  simp only [blochNorm] at h
  rwa [Real.rpow_inv_rpow h0 hp.ne', Real.one_rpow] at h

private lemma ne_zero_of_blochNorm_eq_one (hp : 0 < p) (hnorm : blochNorm j p f = 1) : f ≠ 0 := by
  rintro rfl
  rw [blochNorm_zero j hp] at hnorm
  exact zero_ne_one hnorm

/-- Normalize a nonzero function. -/
private lemma blochNorm_normalize (hp : 0 < p) (hf : f.natDegree ≤ j) (hf0 : f ≠ 0) :
    blochNorm j p (Polynomial.C ((blochNorm j p f : ℂ)⁻¹) * f) = 1 := by
  have h := blochNorm_pos hp hf hf0
  rw [blochNorm_C_mul j hp, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le,
    inv_mul_cancel₀ h.ne']

/-- The coherent states belong to `𝒫ⱼ`. -/
theorem natDegree_blochState_le (j : ℕ) (α β : ℂ) : (blochState j α β).natDegree ≤ j := by
  have h : (Polynomial.C β * Polynomial.X + Polynomial.C (starRingEnd ℂ α)).natDegree ≤ 1 := by
    compute_degree
  simpa [blochState] using Polynomial.natDegree_pow_le_of_le j h

/-! ### Coherent states and the operator `blochShift` -/

private lemma blochState_eq_blochShift (j : ℕ) (α β : ℂ) :
    blochState j α β = blochShift j α β 1 := by
  rw [blochShift, Finset.sum_eq_single 0]
  · simp [blochState]
  · intro k _ hk
    simp [Polynomial.coeff_one, hk]
  · simp

private lemma eval_blochState (j : ℕ) (α β z : ℂ) :
    (blochState j α β).eval z = (β * z + starRingEnd ℂ α) ^ j := by
  simp [blochState]

private lemma finite_blochPole {α β : ℂ} (h : α ≠ 0 ∨ β ≠ 0) :
    {z : ℂ | β * z + starRingEnd ℂ α = 0}.Finite := by
  refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
  simp only [mem_ofPred_eq] at hx hy
  by_cases hb : β = 0
  · have ha : starRingEnd ℂ α = 0 := by simpa [hb] using hx
    exact absurd hb (h.resolve_left (not_not.2 ((map_eq_zero _).1 ha)))
  · exact mul_left_cancel₀ hb (add_right_cancel (hx.trans hy.symm))

private lemma ne_zero_or_of_unit {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : α ≠ 0 ∨ β ≠ 0 := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  simp [hc.1, hc.2] at h

/-- `T⁻¹ T = 1`, with `T⁻¹` given by `(conj α, -β)`. -/
private lemma blochShift_inverse {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (hf : f.natDegree ≤ j) :
    blochShift j (starRingEnd ℂ α) (-β) (blochShift j α β f) = f := by
  have hunit : α * starRingEnd ℂ α + β * starRingEnd ℂ β = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast h
  have hne : starRingEnd ℂ α ≠ 0 ∨ -β ≠ 0 :=
    (ne_zero_or_of_unit h).imp (fun ha ↦ (map_ne_zero _).2 ha) neg_ne_zero.2
  refine Polynomial.eq_of_infinite_eval_eq _ _
    (((finite_blochPole hne).infinite_compl).mono fun z hz ↦ ?_)
  replace hz : -β * z + starRingEnd ℂ (starRingEnd ℂ α) ≠ 0 := hz
  rw [mem_ofPred_eq, eval_blochShift (natDegree_blochShift_le _ _ _ _) hz]
  rw [Complex.conj_conj] at hz ⊢
  rw [map_neg, sub_neg_eq_add]
  set b := -β * z + α with hb
  set w := (starRingEnd ℂ α * z + starRingEnd ℂ β) / b with hw
  have h1 : β * w + starRingEnd ℂ α = b⁻¹ := by
    rw [hw]
    field_simp
    rw [hb]
    linear_combination hunit
  have h2 : α * w - starRingEnd ℂ β = z * b⁻¹ := by
    rw [hw]
    field_simp
    rw [hb]
    linear_combination z * hunit
  have h3 : β * w + starRingEnd ℂ α ≠ 0 := h1 ▸ inv_ne_zero hz
  rw [eval_blochShift hf h3, h1, h2, mul_div_cancel_right₀ _ (inv_ne_zero hz), ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]

/-- `blochShift` takes coherent states to coherent states. -/
private lemma blochShift_blochState {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {γ δ : ℂ}
    (h' : ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = 1) :
    ∃ γ' δ' : ℂ, ‖γ'‖ ^ 2 + ‖δ'‖ ^ 2 = 1 ∧
      blochShift j α β (blochState j γ δ) = blochState j γ' δ' := by
  refine ⟨γ * α - starRingEnd ℂ δ * β, δ * α + starRingEnd ℂ γ * β, ?_, ?_⟩
  · have : ‖γ * α - starRingEnd ℂ δ * β‖ ^ 2 + ‖δ * α + starRingEnd ℂ γ * β‖ ^ 2 =
        (‖α‖ ^ 2 + ‖β‖ ^ 2) * (‖γ‖ ^ 2 + ‖δ‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [this, h, h', one_mul]
  · refine Polynomial.eq_of_infinite_eval_eq _ _
      (((finite_blochPole (ne_zero_or_of_unit h)).infinite_compl).mono fun z hz ↦ ?_)
    replace hz : β * z + starRingEnd ℂ α ≠ 0 := hz
    rw [mem_ofPred_eq, eval_blochShift (natDegree_blochState_le _ _ _) hz, eval_blochState,
      eval_blochState, ← mul_pow]
    congr 1
    rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hz]
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring

/-- The phase of a coherent state is absorbed, if `j ≠ 0`. -/
private lemma C_mul_blochState (hj : j ≠ 0) {w : ℂ} (hw : ‖w‖ = 1) {α β : ℂ}
    (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ∃ α' β' : ℂ, ‖α'‖ ^ 2 + ‖β'‖ ^ 2 = 1 ∧
      Polynomial.C w * blochState j α β = blochState j α' β' := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq w (Nat.pos_of_ne_zero hj)
  have hvn : ‖v‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hj).1 ?_
    rw [← norm_pow, hv, hw]
  refine ⟨α * starRingEnd ℂ v, β * v, ?_, ?_⟩
  · simpa only [norm_mul, RCLike.norm_conj, hvn, mul_one] using h
  · rw [blochState, blochState, ← hv, map_pow Polynomial.C, ← mul_pow]
    congr 1
    simp only [map_mul, Complex.conj_conj]
    ring

/-- Integrals of functions of the density are invariant under `blochShift`. -/
private lemma integral_comp_blochDensity_shift {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (p : ℝ)
    (hf : f.natDegree ≤ j) {Φ : ℝ → ℝ}
    (hΦ : Continuous fun z ↦ Φ (blochDensity j p f z)) :
    ∫ z, Φ (blochDensity j p (blochShift j α β f) z) ∂sphericalMeasure =
      ∫ z, Φ (blochDensity j p f z) ∂sphericalMeasure := by
  have hmp := measurePreserving_blochMoebius h
  have hae : ∀ᵐ z ∂sphericalMeasure, β * z + starRingEnd ℂ α ≠ 0 := by
    have h0 : sphericalMeasure {z : ℂ | β * z + starRingEnd ℂ α = 0} = 0 :=
      withDensity_absolutelyContinuous _ _
        ((finite_blochPole (ne_zero_or_of_unit h)).measure_zero _)
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have h1 : (fun z ↦ Φ (blochDensity j p (blochShift j α β f) z)) =ᵐ[sphericalMeasure]
      fun z ↦ Φ (blochDensity j p f
        ((α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α))) := by
    filter_upwards [hae] with z hz
    rw [blochDensity_blochShift h p hf hz]
  have h2 := integral_map (μ := sphericalMeasure) hmp.measurable.aemeasurable
    (f := fun z ↦ Φ (blochDensity j p f z)) hΦ.aestronglyMeasurable
  rw [hmp.map_eq] at h2
  rw [integral_congr_ae h1, h2]

private lemma integral_blochDensity_blochState (hp : 0 < p) {α β : ℂ}
    (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ∫ z, blochDensity j p (blochState j α β) z ∂sphericalMeasure = (p * j / 2 + 1)⁻¹ := by
  rw [blochState_eq_blochShift, integral_comp_blochDensity_shift h p (by simp) (Φ := fun x ↦ x)
    (continuous_blochDensity j hp 1), integral_blochDensity_one j hp]

/-- The coherent states have norm `1`. -/
theorem blochNorm_blochState (hp : 0 < p) {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    blochNorm j p (blochState j α β) = 1 := by
  have h0 : p * j / 2 + 1 ≠ 0 := by positivity
  rw [blochNorm, integral_blochDensity_blochState hp h, mul_inv_cancel₀ h0, Real.one_rpow]

/-! ### The profile and the distribution function -/

/-- `u = blochLog j f` is the logarithm of the density, almost everywhere. -/
private lemma exp_blochLog_ae (j : ℕ) (hf0 : f ≠ 0) :
    (fun z ↦ Real.exp (p * blochLog j f z)) =ᵐ[sphericalMeasure] blochDensity j p f := by
  have h0 : sphericalMeasure {z | f.IsRoot z} = 0 :=
    withDensity_absolutelyContinuous _ _
      ((Polynomial.finite_setOfPred_isRoot hf0).measure_zero _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
  have hn : 0 < ‖f.eval z‖ := norm_pos_iff.2 hz
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : 0 < (1 + ‖z‖ ^ 2) ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos h1 _
  rw [blochDensity, Real.rpow_def_of_pos (div_pos hn h2), Real.log_div hn.ne' h2.ne',
    Real.log_rpow h1, blochLog, mul_comm]

private lemma isNormalizedProfile_bloch (hj : j ≠ 0) (hp : 0 < p) :
    IsNormalizedProfile (fun t ↦ (p * j / 2 + 1) * Real.exp (p * t))
      (fun t ↦ 1 - Real.exp (2 * t / j)) 0 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hK : 0 < p * j / 2 + 1 := by positivity
  have hcont : Continuous fun t : ℝ ↦ 1 - Real.exp (2 * t / j) := by fun_prop
  refine ⟨contDiff_const.mul (contDiff_const.mul contDiff_id).exp, fun a b hab ↦ ?_, ?_,
    hcont.continuousOn, fun t ht ↦ ?_, ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hab hp)) hK
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hp)).const_mul (p * j / 2 + 1)
  · exact sub_pos.2 (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) hj'))
  · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto 0)
  · have hd : ∀ t : ℝ, deriv (fun t ↦ (p * j / 2 + 1) * Real.exp (p * t)) t *
        (1 - Real.exp (2 * t / j)) = (p * j / 2 + 1) * p * Real.exp (p * t) -
          (p * j / 2 + 1) * p * Real.exp ((p + 2 / j) * t) := by
      intro t
      have h : HasDerivAt (fun t ↦ (p * j / 2 + 1) * Real.exp (p * t))
          ((p * j / 2 + 1) * (Real.exp (p * t) * p)) t :=
        (((hasDerivAt_id t).const_mul p).exp.const_mul (p * j / 2 + 1)).congr_deriv (by simp)
      rw [h.deriv,
        show (p + 2 / j) * t = p * t + 2 * t / j by ring, Real.exp_add]
      ring
    have hq : 0 < p + 2 / j := by positivity
    simp_rw [hd]
    rw [← integral_Iic_eq_integral_Iio,
      integral_sub ((integrableOn_exp_mul_Iic hp 0).const_mul _)
        ((integrableOn_exp_mul_Iic hq 0).const_mul _), integral_const_mul, integral_const_mul,
      integral_exp_mul_Iic hp, integral_exp_mul_Iic hq]
    simp only [mul_zero, Real.exp_zero]
    have h2 : p * j + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- The distribution function of `u₀ = blochLog j 1`. -/
private lemma measure_le_blochLog_one (hj : j ≠ 0) {t : ℝ} (ht : t < 0) :
    sphericalMeasure {z | t ≤ blochLog j 1 z} = ENNReal.ofReal (1 - Real.exp (2 * t / j)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  set a : ℝ := Real.exp (-(2 * t / j)) - 1 with ha
  have ha0 : 0 ≤ a := by
    have : 0 ≤ -(2 * t / j) := by
      rw [neg_nonneg]
      exact (div_neg_of_neg_of_pos (by linarith) hj').le
    have := Real.one_le_exp this
    linarith
  have hset : {z : ℂ | t ≤ blochLog j 1 z} = (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Iic a := by
    ext z
    have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    simp only [blochLog, Polynomial.eval_one, norm_one, Real.log_one, zero_sub,
      mem_ofPred_eq, mem_preimage, mem_Iic, ha]
    rw [le_sub_iff_add_le, add_comm (‖z‖ ^ 2), ← Real.log_le_iff_le_exp h1, le_neg,
      neg_div' , le_div_iff₀ hj', div_mul_eq_mul_div]
    constructor <;> intro h <;> linarith
  have hm : MeasurableSet {z : ℂ | t ≤ blochLog j 1 z} :=
    measurableSet_le measurable_const (measurable_blochLog j 1)
  have hreal : sphericalMeasure.real {z : ℂ | t ≤ blochLog j 1 z} =
      1 - Real.exp (2 * t / j) := by
    have hind : ({z : ℂ | t ≤ blochLog j 1 z}).indicator (1 : ℂ → ℝ) =
        fun z ↦ (Iic a).indicator (1 : ℝ → ℝ) (‖z‖ ^ 2) := by
      rw [hset]
      rfl
    have hfun : (fun s : ℝ ↦ (Iic a).indicator (1 : ℝ → ℝ) s / (1 + s) ^ 2) =
        (Iic a).indicator fun s ↦ ((1 + s) ^ 2)⁻¹ := by
      funext s
      by_cases hs : s ∈ Iic a
      · rw [indicator_of_mem hs, indicator_of_mem hs, Pi.one_apply, one_div]
      · rw [indicator_of_notMem hs, indicator_of_notMem hs, zero_div]
    rw [← integral_indicator_one hm, hind, integral_comp_norm_sq_sphericalMeasure, hfun,
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    have hI : ∫ s in Ioc 0 a, ((1 + s) ^ 2)⁻¹ = 1 - (1 + a)⁻¹ := by
      rw [← intervalIntegral.integral_of_le ha0,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -(1 + s)⁻¹)]
      · simp only [add_zero, inv_one]
        ring
      · intro s hs
        rw [uIcc_of_le ha0] at hs
        have h0 : 1 + s ≠ 0 := by linarith [hs.1]
        refine (((hasDerivAt_id s).const_add 1).fun_inv h0).fun_neg.congr_deriv ?_
        simp only [id_eq, neg_div, neg_neg, one_div]
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_)
        rw [uIcc_of_le ha0] at hs
        have h0 : 0 < 1 + s := by linarith [hs.1]
        positivity
    rw [hI, ha, add_sub_cancel, Real.exp_neg, inv_inv]
  rw [← hreal, ofReal_measureReal]

/-- The distribution function is invariant under `blochShift`. -/
private lemma measure_le_blochLog_blochShift {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    (hf : f.natDegree ≤ j) (hf0 : f ≠ 0) (t : ℝ) :
    sphericalMeasure {z | t ≤ blochLog j (blochShift j α β f) z} =
      sphericalMeasure {z | t ≤ blochLog j f z} := by
  rw [← (measurePreserving_blochMoebius h).measure_preimage
    (measurableSet_le measurable_const (measurable_blochLog j f)).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [blochLog_blochShift_ae h hf hf0] with z hz
  change t ≤ blochLog j (blochShift j α β f) z ↔
    (t ≤ blochLog j f ((α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α)))
  rw [hz]

/-- The coherent states have the same distribution function. -/
private lemma measure_le_blochLog_blochState (hj : j ≠ 0) {α β : ℂ}
    (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {t : ℝ} (ht : t < 0) :
    sphericalMeasure {z | t ≤ blochLog j (blochState j α β) z} =
      ENNReal.ofReal (1 - Real.exp (2 * t / j)) := by
  rw [blochState_eq_blochShift, measure_le_blochLog_blochShift h (by simp) one_ne_zero,
    measure_le_blochLog_one hj ht]

/-- The normalization of Theorem 1.3. -/
private lemma lintegral_exp_blochLog (hp : 0 < p) (hf : f.natDegree ≤ j)
    (hnorm : blochNorm j p f = 1) :
    ∫⁻ z, ENNReal.ofReal ((p * j / 2 + 1) * Real.exp (p * blochLog j f z))
      ∂sphericalMeasure = 1 := by
  have hK : 0 < p * j / 2 + 1 := by positivity
  have h : (fun z ↦ ENNReal.ofReal ((p * j / 2 + 1) * Real.exp (p * blochLog j f z)))
      =ᵐ[sphericalMeasure]
      fun z ↦ ENNReal.ofReal ((p * j / 2 + 1) * blochDensity j p f z) := by
    filter_upwards [exp_blochLog_ae j (ne_zero_of_blochNorm_eq_one hp hnorm)] with z hz
    rw [hz]
  rw [lintegral_congr_ae h, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_blochDensity hp hf).const_mul _)
    (Eventually.of_forall fun z ↦ mul_nonneg hK.le (blochDensity_nonneg _ _ _ _)),
    integral_const_mul, integral_of_blochNorm_eq_one hp hnorm, mul_inv_cancel₀ hK.ne',
    ENNReal.ofReal_one]

/-- The bound `|f|ᵖ (1 + |z|²)^(-pj/2) ≤ 1` for `f` of norm `1`, if `j ≠ 0`. -/
private lemma blochDensity_le_one (hj : j ≠ 0) (hp : 0 < p) (hf : f.natDegree ≤ j)
    (hnorm : blochNorm j p f = 1) (z : ℂ) : blochDensity j p f z ≤ 1 := by
  have := isOpenPosMeasure_sphericalMeasure
  have hf0 := ne_zero_of_blochNorm_eq_one hp hnorm
  have hcr := singleCrossing_blochLog hj hf hf0
  have h1 := SingleCrossing.ae_exp_le_one hp hcr (isNormalizedProfile_bloch hj hp)
    (lintegral_exp_blochLog hp hf hnorm)
  have h2 : ∀ᵐ z ∂sphericalMeasure, blochDensity j p f z ≤ 1 := by
    filter_upwards [h1, exp_blochLog_ae j hf0] with z hz he
    rwa [← he]
  have hopen : IsOpen {z | 1 < blochDensity j p f z} :=
    isOpen_lt continuous_const (continuous_blochDensity j hp f)
  have h0 : sphericalMeasure {z | 1 < blochDensity j p f z} = 0 := by
    rw [MeasureTheory.ae_iff] at h2
    simpa only [not_le] using h2
  replace h0 := (hopen.measure_eq_zero_iff sphericalMeasure).1 h0
  exact not_lt.1 fun h ↦ (h0 ▸ h : z ∈ (∅ : Set ℂ))

/-- The bound (4.1). -/
theorem norm_div_le_blochNorm (hp : 0 < p) (hf : f.natDegree ≤ j) (z : ℂ) :
    ‖f.eval z‖ / (1 + ‖z‖ ^ 2) ^ ((j : ℝ) / 2) ≤ blochNorm j p f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [blochNorm_zero j hp]
  rcases eq_or_ne j 0 with rfl | hj
  · obtain ⟨c, rfl⟩ : ∃ c, f = Polynomial.C c :=
      ⟨_, Polynomial.eq_C_of_natDegree_le_zero hf⟩
    have h1 : blochNorm 0 p 1 = 1 := by
      rw [blochNorm, integral_blochDensity_one 0 hp]
      simp
    have h := blochNorm_C_mul 0 hp c 1
    rw [mul_one, h1, mul_one] at h
    simp [h]
  have hN := blochNorm_pos hp hf hf0
  set g := Polynomial.C ((blochNorm j p f : ℂ)⁻¹) * f with hg
  have hgj : g.natDegree ≤ j := (Polynomial.natDegree_C_mul_le _ _).trans hf
  have h := blochDensity_le_one hj hp hgj (blochNorm_normalize hp hf hf0) z
  rw [blochDensity_eq_rpow] at h
  have h1 : blochDensity j 1 g z ≤ 1 :=
    (Real.rpow_le_rpow_iff (blochDensity_nonneg _ _ _ _) zero_le_one hp).1
      (by rwa [Real.one_rpow])
  rw [hg, blochDensity_C_mul, Real.rpow_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hN.le, inv_mul_le_iff₀ hN, mul_one] at h1
  simpa only [blochDensity, Real.rpow_one] using h1

private lemma blochShift_C_mul (j : ℕ) (α β c : ℂ) (f : Polynomial ℂ) :
    blochShift j α β (Polynomial.C c * f) = Polynomial.C c * blochShift j α β f := by
  simp only [blochShift, Finset.mul_sum, Polynomial.coeff_C_mul, map_mul, mul_assoc]

/-- The radial weight of the sub-mean value property. -/
private lemma lintegral_norm_rpow_mul_weight (hp : 0 < p) (hf : f.natDegree ≤ j) :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖f.eval z‖ ^ p * ((p * j / 2 + 1) *
        (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (1 + ‖z‖ ^ 2) ^ (-(p * j / 2)))) =
      ENNReal.ofReal ((p * j / 2 + 1) * ∫ z, blochDensity j p f z ∂sphericalMeasure) := by
  have hK : 0 < p * j / 2 + 1 := by positivity
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((integrable_blochDensity hp hf).const_mul _)
    (Eventually.of_forall fun z ↦ mul_nonneg hK.le (blochDensity_nonneg _ _ _ _)),
    sphericalMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (((continuous_blochDensity j hp f).measurable.const_mul _).ennreal_ofReal)]
  refine lintegral_congr fun z ↦ ?_
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : blochDensity j p f z = ‖f.eval z‖ ^ p * (1 + ‖z‖ ^ 2) ^ (-(p * j / 2)) := by
    rw [blochDensity, Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg h1.le _),
      ← Real.rpow_mul h1.le, Real.rpow_neg h1.le, div_eq_mul_inv]
    congr 3
    ring
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), h2]
  congr 1
  ring

/-- A function of norm `1` whose density is `1` at `0` is a constant. -/
private lemma eq_C_of_blochDensity_zero (hp : 0 < p) (hf : f.natDegree ≤ j)
    (hnorm : blochNorm j p f = 1) (h0 : blochDensity j p f 0 = 1) :
    f = Polynomial.C (f.eval 0) ∧ ‖f.eval 0‖ = 1 := by
  have hK : 0 < p * j / 2 + 1 := by positivity
  have hn : ‖f.eval 0‖ ^ p = 1 := by
    simpa [blochDensity] using h0
  have hn1 : ‖f.eval 0‖ = 1 :=
    (Real.rpow_left_inj (norm_nonneg _) zero_le_one hp.ne').1 (by rwa [Real.one_rpow])
  refine ⟨?_, hn1⟩
  set ρ : ℝ → ℝ := fun r ↦ (p * j / 2 + 1) * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹ *
    (1 + r ^ 2) ^ (-(p * j / 2)) with hρ
  have huniv : {z : ℂ | ‖z‖ₑ < ⊤} = univ := eq_univ_of_forall fun z ↦ eNorm_lt_top
  have hone : ∫⁻ z in {z : ℂ | ‖z‖ₑ < ⊤}, ENNReal.ofReal (ρ ‖z‖) = 1 := by
    have h := lintegral_norm_rpow_mul_weight (j := j) (f := 1) hp (by simp)
    rw [integral_blochDensity_one j hp, mul_inv_cancel₀ hK.ne', ENNReal.ofReal_one] at h
    simpa only [huniv, Measure.restrict_univ, Polynomial.eval_one, norm_one, Real.one_rpow,
      one_mul] using h
  have hle : ∫⁻ z in {z : ℂ | ‖z‖ₑ < ⊤}, ENNReal.ofReal (‖f.eval z‖ ^ p * ρ ‖z‖) ≤
      ENNReal.ofReal (‖f.eval 0‖ ^ p) := by
    rw [huniv, Measure.restrict_univ, lintegral_norm_rpow_mul_weight hp hf,
      integral_of_blochNorm_eq_one hp hnorm, mul_inv_cancel₀ hK.ne', hn]
  have h := eq_const_of_lintegral_le (R := ⊤) (f := fun z ↦ f.eval z) (ρ := ρ) hp
    f.differentiable.differentiableOn (by fun_prop) (fun r _ _ ↦ by
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1 + r ^ 2 by positivity) (-(p * j / 2))
      simp only [hρ]
      positivity) hone hle
  refine Polynomial.funext fun z ↦ ?_
  rw [Polynomial.eval_C]
  exact h z eNorm_lt_top

/-- A function of degree less than `j` with the distribution function of the coherent states is
`1` somewhere. -/
private lemma exists_blochDensity_one_eq_one (hj : j ≠ 0) (hp : 0 < p) (hf : f.natDegree < j)
    (hnorm : blochNorm j p f = 1)
    (h : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} = 1 - Real.exp (2 * t / j)) :
    ∃ z, blochDensity j 1 f z = 1 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hf0 := ne_zero_of_blochNorm_eq_one hp hnorm
  -- The values of the density come close to `1`.
  have hsup : ∀ t < 0, ∃ z, Real.exp t ≤ blochDensity j 1 f z := by
    intro t ht
    have hpos : sphericalMeasure {z | t ≤ blochLog j f z} ≠ 0 := by
      intro h0
      have h1 := h t ht
      rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
      have : Real.exp (2 * t / j) < 1 :=
        Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) hj')
      linarith
    by_contra hc
    push Not at hc
    refine hpos (measure_mono_null (t := {z | f.IsRoot z}) (fun z hz ↦ ?_)
      (withDensity_absolutelyContinuous _ _
        ((Polynomial.finite_setOfPred_isRoot hf0).measure_zero _)))
    by_contra hz0
    have hn : 0 < ‖f.eval z‖ := norm_pos_iff.2 hz0
    have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
    have h2 : 0 < (1 + ‖z‖ ^ 2) ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos h1 _
    have hd : Real.log (blochDensity j 1 f z) = blochLog j f z := by
      rw [blochDensity, Real.rpow_one, Real.log_div hn.ne' h2.ne', Real.log_rpow h1, blochLog]
    have hd0 : 0 < blochDensity j 1 f z := by
      rw [blochDensity, Real.rpow_one]
      exact div_pos hn h2
    exact (hc z).not_ge ((Real.le_log_iff_exp_le hd0).1 (hd ▸ hz))
  -- The density is small at infinity.
  have hlim : Tendsto (blochDensity j 1 f) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ ↦ (∑ k ∈ Finset.range j, ‖f.coeff k‖) *
        √((1 + ‖z‖ ^ 2)⁻¹)) (cocompact ℂ) (𝓝 0) := by
      have h2 : Tendsto (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) (cocompact ℂ) atTop :=
        tendsto_atTop_add_const_left _ _
          ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℂ)))
      simpa using ((tendsto_inv_atTop_zero.comp h2).sqrt).const_mul
        (∑ k ∈ Finset.range j, ‖f.coeff k‖)
    refine squeeze_zero (blochDensity_nonneg j 1 f) (fun z ↦ ?_) h1
    have h0 : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by positivity
    have := norm_eval_mul_rpow_le hf z
    rwa [Real.inv_rpow h0, ← div_eq_mul_inv,
      ← Real.rpow_one (‖f.eval z‖ / _)] at this
  obtain ⟨z₁, hz₁⟩ := hsup (-1) (by norm_num)
  obtain ⟨z₀, hz₀⟩ := (continuous_blochDensity j one_pos f).exists_forall_ge' z₁
    (hlim.eventually (eventually_le_nhds ((Real.exp_pos _).trans_le hz₁)))
  have hle : blochDensity j 1 f z₀ ≤ 1 := by
    refine (Real.rpow_le_rpow_iff (blochDensity_nonneg _ _ _ _) zero_le_one hp).1 ?_
    rw [← blochDensity_eq_rpow, Real.one_rpow]
    exact blochDensity_le_one hj hp hf.le hnorm z₀
  refine ⟨z₀, le_antisymm hle ?_⟩
  have h1 : Tendsto Real.exp (𝓝[<] 0) (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    rwa [Real.exp_zero] at h
  refine le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  obtain ⟨z, hz⟩ := hsup t ht
  exact hz.trans (hz₀ z)

/-- The coherent states among the functions of degree less than `j`. -/
private lemma exists_eq_blochState_of_natDegree_lt (hj : j ≠ 0) (hp : 0 < p)
    (hf : f.natDegree < j) (hnorm : blochNorm j p f = 1)
    (h : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} = 1 - Real.exp (2 * t / j)) :
    ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = blochState j α β := by
  obtain ⟨z₀, hz₀⟩ := exists_blochDensity_one_eq_one hj hp hf hnorm h
  -- Move the maximum to `0`.
  set c : ℝ := √(1 + ‖z₀‖ ^ 2)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  set α : ℂ := (c : ℂ)⁻¹ with hα
  set β : ℂ := -(starRingEnd ℂ z₀) * (c : ℂ)⁻¹ with hβ
  have hcn : ‖(c : ℂ)⁻¹‖ = c⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hunit : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have e : c ^ 2 = 1 + ‖z₀‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [hα, hβ, norm_mul, norm_neg, RCLike.norm_conj, hcn]
    field_simp
    linear_combination -e
  have hcα : starRingEnd ℂ α = α := by rw [hα, map_inv₀, Complex.conj_ofReal]
  have hα0 : α ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hc0.ne')
  have hb : β * 0 + starRingEnd ℂ α ≠ 0 := by rwa [mul_zero, zero_add, hcα]
  have hφ : (α * 0 - starRingEnd ℂ β) / (β * 0 + starRingEnd ℂ α) = z₀ := by
    have e : starRingEnd ℂ β = -z₀ * α := by
      rw [hβ, map_mul, map_neg, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
    rw [mul_zero, mul_zero, zero_add, zero_sub, hcα, e, neg_mul, neg_neg,
      mul_div_cancel_right₀ _ hα0]
  set g := blochShift j α β f with hg
  have hgj : g.natDegree ≤ j := natDegree_blochShift_le _ _ _ _
  have hgn : blochNorm j p g = 1 := by
    rw [← hnorm, blochNorm, blochNorm, integral_comp_blochDensity_shift hunit p hf.le
      (Φ := fun x ↦ x) (continuous_blochDensity j hp f)]
  have hg0 : blochDensity j p g 0 = 1 := by
    rw [hg, blochDensity_blochShift hunit p hf.le hb, hφ, blochDensity_eq_rpow, hz₀,
      Real.one_rpow]
  obtain ⟨hC, hw⟩ := eq_C_of_blochDensity_zero hp hgj hgn hg0
  -- Move back.
  have hunit' : ‖starRingEnd ℂ α‖ ^ 2 + ‖-β‖ ^ 2 = 1 := by
    rwa [RCLike.norm_conj, norm_neg]
  have hf' : f = Polynomial.C (g.eval 0) * blochState j (starRingEnd ℂ α) (-β) := by
    rw [blochState_eq_blochShift, ← blochShift_C_mul, mul_one, ← hC, hg,
      blochShift_inverse hunit hf.le]
  obtain ⟨α', β', h', he⟩ := C_mul_blochState hj hw hunit'
  exact ⟨α', β', h', hf'.trans he⟩

/-- The functions of norm `1` with the distribution function of the coherent states are coherent
states. -/
theorem exists_eq_blochState (hj : j ≠ 0) (hp : 0 < p) (hf : f.natDegree ≤ j)
    (hnorm : blochNorm j p f = 1)
    (h : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} = 1 - Real.exp (2 * t / j)) :
    ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = blochState j α β := by
  rcases lt_or_eq_of_le hf with hlt | heq
  · exact exists_eq_blochState_of_natDegree_lt hj hp hlt hnorm h
  -- Reduction: a root of `f` is moved to infinity.
  have hf0 := ne_zero_of_blochNorm_eq_one hp hnorm
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hf0, heq]
    exact_mod_cast hj
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hdeg
  set c : ℝ := √(1 + ‖a‖ ^ 2)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  set β : ℂ := (c : ℂ)⁻¹ with hβ
  have hβn : ‖β‖ = c⁻¹ := by rw [hβ, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hunit : ‖a * β‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have e : c ^ 2 = 1 + ‖a‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [norm_mul, hβn]
    field_simp
    linear_combination -e
  set g := blochShift j (a * β) β f with hg
  have hg0 : g ≠ 0 := blochShift_ne_zero hunit hf hf0
  have hgj : g.natDegree < j := by
    refine lt_of_le_of_ne (natDegree_blochShift_le _ _ _ _) fun h ↦ ?_
    apply Polynomial.leadingCoeff_ne_zero.2 hg0
    rw [Polynomial.leadingCoeff, h, hg, coeff_blochShift_top hf, ha.eq_zero, mul_zero]
  have hgn : blochNorm j p g = 1 := by
    rw [← hnorm, blochNorm, blochNorm, integral_comp_blochDensity_shift hunit p hf
      (Φ := fun x ↦ x) (continuous_blochDensity j hp f)]
  have hgd : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j g z} =
      1 - Real.exp (2 * t / j) := fun t ht ↦ by
    rw [← h t ht, measureReal_def, measureReal_def, hg,
      measure_le_blochLog_blochShift hunit hf hf0]
  obtain ⟨γ, δ, h', he⟩ := exists_eq_blochState_of_natDegree_lt hj hp hgj hgn hgd
  have hunit' : ‖starRingEnd ℂ (a * β)‖ ^ 2 + ‖-β‖ ^ 2 = 1 := by
    rwa [RCLike.norm_conj, norm_neg]
  obtain ⟨γ', δ', h'', he'⟩ := blochShift_blochState hunit' h'
  refine ⟨γ', δ', h'', ?_⟩
  rw [← he', ← he, hg, blochShift_inverse hunit hf]

/-! ### The functionals -/

private lemma continuous_comp_blochDensity (hj : j ≠ 0) (hp : 0 < p)
    (hGc : ContinuousOn G (Icc 0 1)) (hf : f.natDegree ≤ j) (hnorm : blochNorm j p f = 1) :
    Continuous fun z ↦ G (blochDensity j p f z) :=
  hGc.comp_continuous (continuous_blochDensity j hp f) fun z ↦
    ⟨blochDensity_nonneg _ _ _ _, blochDensity_le_one hj hp hf hnorm z⟩

private lemma integrable_comp_blochDensity (hj : j ≠ 0) (hp : 0 < p)
    (hGc : ContinuousOn G (Icc 0 1)) (hf : f.natDegree ≤ j) (hnorm : blochNorm j p f = 1) :
    Integrable (fun z ↦ G (blochDensity j p f z)) sphericalMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  exact Integrable.of_bound
    (continuous_comp_blochDensity hj hp hGc hf hnorm).aestronglyMeasurable C
    (Eventually.of_forall fun z ↦
      hC _ ⟨blochDensity_nonneg _ _ _ _, blochDensity_le_one hj hp hf hnorm z⟩)

private lemma extIntegral_exp_blochLog (hj : j ≠ 0) (hp : 0 < p)
    (hGc : ContinuousOn G (Icc 0 1)) (hf : f.natDegree ≤ j) (hnorm : blochNorm j p f = 1) :
    extIntegral sphericalMeasure (fun z ↦ G (Real.exp (p * blochLog j f z))) =
      ((∫ z, G (blochDensity j p f z) ∂sphericalMeasure : ℝ) : EReal) := by
  rw [← extIntegral_eq_integral (integrable_comp_blochDensity hj hp hGc hf hnorm)]
  refine extIntegral_congr_ae ?_
  filter_upwards [exp_blochLog_ae j (ne_zero_of_blochNorm_eq_one hp hnorm)] with z hz
  rw [hz]

/-- The functional has the same value at all coherent states. -/
private lemma integral_comp_blochDensity_blochState (hj : j ≠ 0) (hp : 0 < p)
    (hGc : ContinuousOn G (Icc 0 1)) {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ∫ z, G (blochDensity j p (blochState j α β) z) ∂sphericalMeasure =
      ∫ z, G (blochDensity j p 1 z) ∂sphericalMeasure := by
  have h1 : blochNorm j p 1 = 1 := by
    have h0 : p * j / 2 + 1 ≠ 0 := by positivity
    rw [blochNorm, integral_blochDensity_one j hp, mul_inv_cancel₀ h0, Real.one_rpow]
  rw [blochState_eq_blochShift]
  exact integral_comp_blochDensity_shift h p (by simp)
    (continuous_comp_blochDensity hj hp hGc (by simp) h1)

/-- The entropy integral of the function `1`, for `p = 2`. -/
private lemma integral_mul_log_blochDensity_one (j : ℕ) :
    ∫ z, blochDensity j 2 1 z * Real.log (blochDensity j 2 1 z) ∂sphericalMeasure =
      -(j : ℝ) / (j + 1) ^ 2 := by
  have hd : ∀ z : ℂ, blochDensity j 2 1 z = (1 + ‖z‖ ^ 2) ^ (-(j : ℝ)) := fun z ↦ by
    rw [blochDensity_one]
    congr 1
    ring
  simp_rw [hd]
  rw [integral_comp_norm_sq_sphericalMeasure
    (fun t ↦ (1 + t) ^ (-(j : ℝ)) * Real.log ((1 + t) ^ (-(j : ℝ))))]
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  -- A primitive of `(1 + t) ^ (-(j + 2)) * log (1 + t)`.
  set Φ : ℝ → ℝ := fun t ↦ -((1 + t) ^ (-((j : ℝ) + 1)) *
    (Real.log (1 + t) / (j + 1) + 1 / (j + 1) ^ 2)) with hΦ
  have hΦd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt Φ ((1 + t) ^ (-((j : ℝ) + 2)) * Real.log (1 + t)) t := by
    intro t (ht : 0 ≤ t)
    have h0 : (0 : ℝ) < 1 + t := by linarith
    have h1 := (((hasDerivAt_id t).const_add 1).rpow_const (p := -((j : ℝ) + 1))
      (Or.inl h0.ne'))
    have h2 := ((((hasDerivAt_id t).const_add 1).log h0.ne').div_const ((j : ℝ) + 1)).add_const
      (1 / ((j : ℝ) + 1) ^ 2)
    refine (h1.fun_mul h2).fun_neg.congr_deriv ?_
    simp only [id_eq]
    rw [show -((j : ℝ) + 1) - 1 = -((j : ℝ) + 2) by ring,
      show -((j : ℝ) + 1) = -((j : ℝ) + 2) + 1 by ring, Real.rpow_add_one h0.ne']
    field_simp
    ring
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    have h2 := (tendsto_rpow_neg_atTop hj1).comp h1
    have h3 : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / (1 + t) ^ ((j : ℝ) + 1)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hj1).tendsto_div_nhds_zero.comp h1
    have h4 := ((h3.div_const ((j : ℝ) + 1)).add
      (h2.mul_const (1 / ((j : ℝ) + 1) ^ 2))).neg
    rw [zero_div, zero_mul, add_zero, neg_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h0 : (0 : ℝ) ≤ 1 + t := by linarith
    simp only [hΦ, Function.comp_apply, Real.rpow_neg h0]
    ring
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + t) ^ (-((j : ℝ) + 2)) * Real.log (1 + t) :=
    fun t (ht : 0 < t) ↦ mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.log_nonneg (by linarith))
  have hI := integral_Ioi_of_hasDerivAt_of_nonneg' hΦd hpos hlim
  have h0 : Φ 0 = -(1 / ((j : ℝ) + 1) ^ 2) := by
    simp [hΦ]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦
    -(j : ℝ) * ((1 + t) ^ (-((j : ℝ) + 2)) * Real.log (1 + t))) fun t (ht : 0 < t) ↦ ?_,
    integral_const_mul, hI, h0]
  · ring
  · have h0 : (0 : ℝ) < 1 + t := by linarith
    have e : (1 + t) ^ (-((j : ℝ) + 2)) = (1 + t) ^ (-(j : ℝ)) / (1 + t) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_sub h0]
      congr 1
      ring
    dsimp only
    rw [Real.log_rpow h0, e]
    ring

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
  have hK : 0 < p * j / 2 + 1 := by positivity
  have hf0 := ne_zero_of_blochNorm_eq_one hp hnorm
  have hcr := singleCrossing_blochLog hj hf hf0
  have hF := isNormalizedProfile_bloch hj hp
  have hn := lintegral_exp_blochLog hp hf hnorm
  have key : ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
      AEMeasurable (blochLog j (blochState j α β)) sphericalMeasure ∧
      (∀ t < 0, sphericalMeasure {z | t ≤ blochLog j (blochState j α β) z} =
        ENNReal.ofReal (1 - Real.exp (2 * t / j))) ∧
      extIntegral sphericalMeasure
          (fun z ↦ G (Real.exp (p * blochLog j (blochState j α β) z))) =
        ((∫ z, G (blochDensity j p (blochState j α β) z) ∂sphericalMeasure : ℝ) : EReal) :=
    fun α β h ↦ ⟨(measurable_blochLog _ _).aemeasurable,
      fun t ht ↦ measure_le_blochLog_blochState hj h ht,
      extIntegral_exp_blochLog hj hp hGc (natDegree_blochState_le _ _ _)
        (blochNorm_blochState hp h)⟩
  have hE := extIntegral_exp_blochLog hj hp hGc hf hnorm
  refine ⟨fun α β h ↦ ?_, fun hlin α β h heq ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key α β h
    have := SingleCrossing.extIntegral_exp_le hK hcr hF hn h1 h2 hG hGc hG0
    rwa [hE, h3, EReal.coe_le_coe_iff] at this
  · obtain ⟨h1, h2, h3⟩ := key α β h
    refine exists_eq_blochState hj hp hf hnorm
      (SingleCrossing.eq_of_extIntegral_exp_eq hK hcr hF hn h1 h2 hG hGc hG0 hlin ?_ ?_)
    · rw [hE, h3, heq]
    · rw [hE]
      exact EReal.coe_ne_bot _

/-- **The contractive inequality (4.2)**, for `0 < p < q`, with the case of equality. -/
theorem blochNorm_le_blochNorm {q : ℝ} (hj : j ≠ 0) (hp : 0 < p) (hpq : p < q)
    (hf : f.natDegree ≤ j) :
    blochNorm j q f ≤ blochNorm j p f ∧ (blochNorm j q f = blochNorm j p f ↔
      ∃ c α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = Polynomial.C c * blochState j α β) := by
  have hq : 0 < q := hp.trans hpq
  have hunit : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp
  have hstate : ∀ (c α β : ℂ), ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
      f = Polynomial.C c * blochState j α β → blochNorm j q f = blochNorm j p f := by
    rintro c α β h rfl
    rw [blochNorm_C_mul j hq, blochNorm_C_mul j hp, blochNorm_blochState hq h,
      blochNorm_blochState hp h]
  rcases eq_or_ne f 0 with rfl | hf0
  · have h0 : blochNorm j q 0 = blochNorm j p 0 := by
      rw [blochNorm_zero j hq, blochNorm_zero j hp]
    exact ⟨h0.le, fun _ ↦ ⟨0, 1, 0, hunit, by simp⟩, fun _ ↦ h0⟩
  set N := blochNorm j p f
  have hN : 0 < N := blochNorm_pos hp hf hf0
  set g := Polynomial.C ((N : ℂ)⁻¹) * f with hgdef
  have hgj : g.natDegree ≤ j := (Polynomial.natDegree_C_mul_le _ _).trans hf
  have hgn : blochNorm j p g = 1 := blochNorm_normalize hp hf hf0
  have hfg : f = Polynomial.C (N : ℂ) * g := by
    rw [hgdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hN.ne'),
      map_one, one_mul]
  have hqf : blochNorm j q f = N * blochNorm j q g := by
    conv_lhs => rw [hfg]
    rw [blochNorm_C_mul j hq, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have hr : 1 < q / p := (one_lt_div hp).2 hpq
  set G : ℝ → ℝ := fun x ↦ x ^ (q / p) with hGdef
  have hG : ConvexOn ℝ (Icc 0 1) G :=
    (convexOn_rpow hr.le).subset Icc_subset_Ici_self (convex_Icc _ _)
  have hGc : ContinuousOn G (Icc 0 1) :=
    (Real.continuous_rpow_const (zero_le_one.trans hr.le)).continuousOn
  have hG0 : G 0 = 0 := Real.zero_rpow (zero_lt_one.trans hr).ne'
  have hlin : ¬ IsLinearOn G 1 := by
    rintro ⟨a, ha⟩
    have h1 := ha 1 ⟨zero_le_one, le_rfl⟩
    have h2 := ha (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [hGdef, Real.one_rpow, mul_one] at h1 h2
    rw [← h1, one_mul] at h2
    have := Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (by norm_num) (by norm_num) hr
    rw [Real.rpow_one, h2] at this
    exact lt_irrefl _ this
  have hGd : ∀ z, G (blochDensity j p g z) = blochDensity j q g z := fun z ↦ by
    rw [hGdef, blochDensity_eq_rpow j p, blochDensity_eq_rpow j q]
    dsimp only
    rw [← Real.rpow_mul (blochDensity_nonneg _ _ _ _), mul_div_cancel₀ _ hp.ne']
  have h41 := theorem4_1 hj hp hG hGc hG0 hgj hgn
  have hstateInt : ∫ z, G (blochDensity j p (blochState j 1 0) z) ∂sphericalMeasure =
      (q * j / 2 + 1)⁻¹ := by
    rw [integral_comp_blochDensity_blochState hj hp hGc hunit,
      ← integral_blochDensity_one j hq]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [hGdef, blochDensity_eq_rpow j p, blochDensity_eq_rpow j q]
    rw [← Real.rpow_mul (blochDensity_nonneg _ _ _ _), mul_div_cancel₀ _ hp.ne']
  have hgint : ∫ z, G (blochDensity j p g z) ∂sphericalMeasure =
      ∫ z, blochDensity j q g z ∂sphericalMeasure :=
    integral_congr_ae (Eventually.of_forall hGd)
  have hK : 0 < q * j / 2 + 1 := by positivity
  have hle : blochNorm j q g ≤ 1 := by
    have h := h41.1 1 0 hunit
    rw [hstateInt, hgint] at h
    refine Real.rpow_le_one (mul_nonneg hK.le
      (integral_nonneg fun _ ↦ blochDensity_nonneg _ _ _ _)) ?_ (inv_nonneg.2 hq.le)
    exact (mul_le_mul_of_nonneg_left h hK.le).trans_eq (mul_inv_cancel₀ hK.ne')
  refine ⟨by rw [hqf]; exact mul_le_of_le_one_right hN.le hle, fun heq ↦ ?_,
    fun ⟨c, α, β, h, he⟩ ↦ hstate c α β h he⟩
  have hg1 : blochNorm j q g = 1 := by
    rw [hqf] at heq
    exact (mul_eq_left₀ hN.ne').1 heq
  have heqI : ∫ z, G (blochDensity j p g z) ∂sphericalMeasure =
      ∫ z, G (blochDensity j p (blochState j 1 0) z) ∂sphericalMeasure := by
    rw [hstateInt, hgint, integral_of_blochNorm_eq_one hq hg1]
  obtain ⟨α, β, h, he⟩ := h41.2 hlin 1 0 hunit heqI
  exact ⟨N, α, β, h, he ▸ hfg⟩

/-- **The generalized Wehrl conjecture** for `SU(2)`, with the case of equality: the entropy of a
function of norm `1` is at least `j / (j + 1)`. -/
theorem wehrl_entropy_bloch (hj : j ≠ 0) (hf : f.natDegree ≤ j) (hnorm : blochNorm j 2 f = 1) :
    (j : ℝ) / (j + 1) ≤
      -(j + 1) * ∫ z, blochDensity j 2 f z * Real.log (blochDensity j 2 f z) ∂sphericalMeasure ∧
    ((j : ℝ) / (j + 1) =
      -(j + 1) * ∫ z, blochDensity j 2 f z * Real.log (blochDensity j 2 f z) ∂sphericalMeasure ↔
      ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = blochState j α β) := by
  set G : ℝ → ℝ := fun x ↦ x * Real.log x with hGdef
  have hunit : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp
  have hG : ConvexOn ℝ (Icc 0 1) G :=
    Real.convexOn_mul_log.subset Icc_subset_Ici_self (convex_Icc _ _)
  have hGc : ContinuousOn G (Icc 0 1) := Real.continuous_mul_log.continuousOn
  have hG0 : G 0 = 0 := by simp [hGdef]
  have hlin : ¬ IsLinearOn G 1 := by
    rintro ⟨a, ha⟩
    have h1 := ha 1 ⟨zero_le_one, le_rfl⟩
    have h2 := ha (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [hGdef, Real.log_one, mul_zero, mul_one] at h1 h2
    rw [← h1, zero_mul, mul_eq_zero] at h2
    have : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rcases h2 with h2 | h2
    · norm_num at h2
    · exact this.ne h2
  have h2 : (0 : ℝ) < 2 := two_pos
  have hstate : ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
      ∫ z, G (blochDensity j 2 (blochState j α β) z) ∂sphericalMeasure =
        -(j : ℝ) / (j + 1) ^ 2 := fun α β h ↦ by
    rw [integral_comp_blochDensity_blochState hj h2 hGc h]
    exact integral_mul_log_blochDensity_one j
  have h41 := theorem4_1 hj h2 hG hGc hG0 hf hnorm
  have hineq := h41.1 1 0 hunit
  rw [hstate 1 0 hunit] at hineq
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  have e : (j : ℝ) / (j + 1) = -(j + 1) * (-(j : ℝ) / (j + 1) ^ 2) := by
    field_simp
  refine ⟨?_, fun heq ↦ ?_, fun ⟨α, β, h, he⟩ ↦ ?_⟩
  · rw [e]
    exact mul_le_mul_of_nonpos_left hineq (neg_nonpos.2 hj1.le)
  · refine h41.2 hlin 1 0 hunit ?_
    rw [hstate 1 0 hunit]
    exact mul_left_cancel₀ (neg_ne_zero.2 hj1.ne') (heq.symm.trans e)
  · rw [e, he]
    exact congrArg _ (hstate α β h).symm

/-- The distribution function of the coherent states decreases from `1` to `0`. -/
private lemma strictAntiOn_bijOn_blochProfile (hj : j ≠ 0) :
    StrictAntiOn (fun t : ℝ ↦ 1 - Real.exp (2 * t / j)) (Iio 0) ∧
      BijOn (fun t : ℝ ↦ 1 - Real.exp (2 * t / j)) (Iio 0)
        (massInterval (sphericalMeasure univ)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hmass : massInterval (sphericalMeasure univ) = Ioo (0 : ℝ) 1 := by
    ext x
    simp [massInterval]
  have hanti : StrictAntiOn (fun t : ℝ ↦ 1 - Real.exp (2 * t / j)) (Iio 0) :=
    fun a _ b _ hab ↦ by
      have : Real.exp (2 * a / j) < Real.exp (2 * b / j) :=
        Real.exp_lt_exp.2 (by gcongr)
      dsimp only
      linarith
  refine ⟨hanti, ?_⟩
  rw [hmass]
  refine ⟨fun t ht ↦ ?_, hanti.injOn, fun s hs ↦ ?_⟩
  · have h1 : Real.exp (2 * t / j) < 1 := Real.exp_lt_one_iff.2
      (div_neg_of_neg_of_pos (by linarith [mem_Iio.1 ht]) hj')
    exact ⟨by linarith, by linarith [Real.exp_pos (2 * t / j)]⟩
  · have h1 : 0 < 1 - s := by linarith [hs.2]
    have h2 : Real.log (1 - s) < 0 := Real.log_neg h1 (by linarith [hs.1])
    refine ⟨j / 2 * Real.log (1 - s), mul_neg_of_pos_of_neg (half_pos hj') h2, ?_⟩
    have e : 2 * (j / 2 * Real.log (1 - s)) / j = Real.log (1 - s) := by field_simp
    dsimp only
    rw [e, Real.exp_log h1, sub_sub_cancel]

/-- The superlevel sets of the density of a coherent state. -/
private lemma measureReal_superlevel (hj : j ≠ 0) (hp : 0 < p)
    (hnorm : blochNorm j p f = 1)
    (h : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} = 1 - Real.exp (2 * t / j))
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    sphericalMeasure.real {z | c ≤ blochDensity j p f z} = 1 - c ^ (2 / (p * j)) := by
  have ht : Real.log c / p < 0 := div_neg_of_neg_of_pos (Real.log_neg hc.1 hc.2) hp
  have hset : {z | c ≤ blochDensity j p f z} =ᵐ[sphericalMeasure]
      {z | Real.log c / p ≤ blochLog j f z} := by
    filter_upwards [exp_blochLog_ae j (p := p) (ne_zero_of_blochNorm_eq_one hp hnorm)] with z hz
    rw [← hz, ← Real.log_le_iff_le_exp hc.1, div_le_iff₀' hp]
  rw [measureReal_congr hset, h _ ht, Real.rpow_def_of_pos hc.1]
  congr 2
  field_simp

/-- A superlevel set of the density of a coherent state, of measure in `(0, 1)`, has its level in
`(0, 1)`. -/
private lemma mem_Ioo_of_superlevel (hj : j ≠ 0) (hp : 0 < p)
    (hnorm : blochNorm j p f = 1)
    (h : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} = 1 - Real.exp (2 * t / j))
    {t : ℝ} (h0 : 0 < sphericalMeasure.real {z | t ≤ blochDensity j p f z})
    (h1 : sphericalMeasure.real {z | t ≤ blochDensity j p f z} < 1) : t ∈ Ioo (0 : ℝ) 1 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  refine ⟨not_le.1 fun ht ↦ ?_, not_le.1 fun ht ↦ ?_⟩
  · have : {z | t ≤ blochDensity j p f z} = univ :=
      eq_univ_of_forall fun z ↦ ht.trans (blochDensity_nonneg j p f z)
    rw [this, probReal_univ] at h1
    exact lt_irrefl _ h1
  · set m := sphericalMeasure.real {z | t ≤ blochDensity j p f z}
    have hle : ∀ c ∈ Ioo (0 : ℝ) 1, m ≤ 1 - c ^ (2 / (p * j)) := fun c hc ↦ by
      rw [← measureReal_superlevel hj hp hnorm h hc]
      exact measureReal_mono fun z (hz : t ≤ _) ↦ (hc.2.le.trans ht).trans hz
    have hlim : Tendsto (fun c : ℝ ↦ 1 - c ^ (2 / (p * j))) (𝓝[<] 1) (𝓝 0) := by
      have h2 := ((Real.continuousAt_rpow_const 1 (2 / (p * j)) (Or.inl one_ne_zero)).tendsto
        ).const_sub 1
      rw [Real.one_rpow, sub_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have : m ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc using hle c hc
    exact absurd h0 (not_lt.2 this)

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
  have hK : 0 < p * j / 2 + 1 := by positivity
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hf0 := ne_zero_of_blochNorm_eq_one hp hnorm
  have hae := exp_blochLog_ae j (p := p) hf0
  have hν : ∀ t < (0 : ℝ), 1 - Real.exp (2 * t / j) ∈ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    have h1 : Real.exp (2 * t / j) < 1 :=
      Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) hj')
    exact ⟨by linarith, by linarith [Real.exp_pos (2 * t / j)]⟩
  obtain ⟨hanti, hbij⟩ := strictAntiOn_bijOn_blochProfile hj
  have hq : ∀ t < (0 : ℝ), (fun s ↦ (1 - s) ^ (p * j / 2)) (1 - Real.exp (2 * t / j)) =
      Real.exp (p * t) := fun t _ ↦ by
    dsimp only
    rw [sub_sub_cancel, ← Real.exp_mul]
    congr 1
    field_simp
  have h := SingleCrossing.setLIntegral_exp_le (q := fun s ↦ (1 - s) ^ (p * j / 2)) hK
    (singleCrossing_blochLog hj hf hf0) (isNormalizedProfile_bloch hj hp) hanti hbij hq
    (lintegral_exp_blochLog hp hf hnorm) hG hGc hG0 hGpos hΩ
  have hint : ∫⁻ z in Ω, ENNReal.ofReal (G (Real.exp (p * blochLog j f z))) ∂sphericalMeasure =
      ∫⁻ z in Ω, ENNReal.ofReal (G (blochDensity j p f z)) ∂sphericalMeasure := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with z hz
    rw [hz]
  have hset : ∀ c : ℝ, {z | c ≤ Real.exp (p * blochLog j f z)} =ᵐ[sphericalMeasure]
      {z | c ≤ blochDensity j p f z} := fun c ↦ by
    filter_upwards [hae] with z hz
    rw [hz]
  rw [hint] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hfull : ∀ A : Set ℂ, MeasurableSet A → sphericalMeasure A = 1 →
      A =ᵐ[sphericalMeasure] univ := fun A hA h ↦
    ae_eq_univ.2 ((prob_compl_eq_zero_iff hA).2 h)
  have hstate : (∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ f = blochState j α β) →
      ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} =
        1 - Real.exp (2 * t / j) := by
    rintro ⟨α, β, hu, he⟩ t ht
    rw [measureReal_def, he, measure_le_blochLog_blochState hj hu ht,
      ENNReal.toReal_ofReal (hν t ht).1.le]
  have huniv : sphericalMeasure (univ : Set ℂ) = 1 := measure_univ
  refine ⟨h1, fun hΩ0 hcase ↦ ?_, fun hlin hΩ1 ↦ (h4 hlin (by rw [hΩ1, huniv])).2
    (hfull Ω hΩ hΩ1)⟩
  rcases lt_or_eq_of_le (prob_le_one (μ := sphericalMeasure) (s := Ω)) with hlt | h1Ω
  · rw [h2 hΩ0 (by rwa [huniv])]
    constructor
    · rintro ⟨hd, hΩe⟩
      exact ⟨exists_eq_blochState hj hp hf hnorm hd, _, hΩe.trans (hset _)⟩
    · rintro ⟨hs, t, hΩt⟩
      have hd := hstate hs
      have hmΩ : sphericalMeasure.real Ω =
          sphericalMeasure.real {z | t ≤ blochDensity j p f z} :=
        measureReal_congr hΩt
      have hΩpos : 0 < sphericalMeasure.real Ω :=
        ENNReal.toReal_pos hΩ0 (measure_ne_top _ _)
      have hΩlt : sphericalMeasure.real Ω < 1 := by
        rw [measureReal_def, ← ENNReal.toReal_one]
        exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      obtain ⟨ht0, ht1⟩ := mem_Ioo_of_superlevel hj hp hnorm hd (hmΩ ▸ hΩpos) (hmΩ ▸ hΩlt)
      have hm := measureReal_superlevel hj hp hnorm hd ⟨ht0, ht1⟩
      have e : (1 - (sphericalMeasure Ω).toReal) ^ (p * j / 2) = t := by
        rw [← measureReal_def, hmΩ, hm, sub_sub_cancel, ← Real.rpow_mul ht0.le]
        have : 2 / (p * j) * (p * j / 2) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rw [e]
      exact ⟨hd, hΩt.trans (hset t).symm⟩
  · have hlin : ¬ IsLinearOn G 1 := hcase.resolve_right (by rw [h1Ω]; exact lt_irrefl _)
    rw [h3 hlin (by rw [h1Ω, huniv])]
    constructor
    · rintro ⟨hd, hΩe⟩
      refine ⟨exists_eq_blochState hj hp hf hnorm hd, 0, hΩe.trans ?_⟩
      have : {z | (0 : ℝ) ≤ blochDensity j p f z} = univ :=
        eq_univ_of_forall fun z ↦ blochDensity_nonneg j p f z
      rw [this]
    · rintro ⟨hs, -, -⟩
      exact ⟨hstate hs, hfull Ω hΩ h1Ω⟩

end Monotonicity
