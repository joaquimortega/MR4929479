/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Main
public import Monotonicity.Isoperimetric.Sphere
public import Monotonicity.Applications.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import AnalysisToolkit.Complex.Polar

/-!
# The space `𝒫ⱼ` on the sphere

The action of `SU(2)` on `𝒫ⱼ`, and Theorem 1.2 on the sphere for the
function `log (|f(z)| / (1 + |z|²)^(j/2))`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- The function `u = log (|f(z)| / (1 + |z|²)^(j/2))`. -/
noncomputable def blochLog (j : ℕ) (f : Polynomial ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f.eval z‖ - (j : ℝ) / 2 * Real.log (1 + ‖z‖ ^ 2)

/-- The spherical measure has total mass `1`. -/
instance isProbabilityMeasure_sphericalMeasure : IsProbabilityMeasure sphericalMeasure := by
  have h1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + t) ^ 2)⁻¹ = 1 := by
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) ((1 + t) ^ 2)⁻¹ t := by
      intro t ht
      have h0 : 1 + t ≠ 0 := by
        have : (0 : ℝ) ≤ t := ht
        positivity
      refine (((hasDerivAt_id t).const_add 1).fun_inv h0).fun_neg.congr_deriv ?_
      simp only [id_eq]
      ring
    have hlim : Tendsto (fun t : ℝ ↦ -(1 + t)⁻¹) atTop (𝓝 (-0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)).neg
    have hpos : ∀ t ∈ Ioi (0 : ℝ), (0 : ℝ) ≤ ((1 + t) ^ 2)⁻¹ := fun t _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim)
      (ae_restrict_of_forall_mem measurableSet_Ioi hpos),
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
    simp
  refine ⟨?_⟩
  have h := AnalysisToolkit.lintegral_comp_norm_sub_sq 0
    (F := fun t ↦ ENNReal.ofReal (Real.pi * (1 + t) ^ 2)⁻¹) (by fun_prop)
  simp only [sub_zero] at h
  rw [sphericalMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h]
  simp_rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
  rw [lintegral_const_mul _ (by fun_prop), h1, mul_one,
    ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

/-- The operator `T f(z) = (βz + conj α)^j f((αz - conj β) / (βz + conj α))` on `𝒫ⱼ`. -/
noncomputable def blochShift (j : ℕ) (α β : ℂ) (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (j + 1), Polynomial.C (f.coeff k) *
    (Polynomial.C α * Polynomial.X - Polynomial.C (starRingEnd ℂ β)) ^ k *
      (Polynomial.C β * Polynomial.X + Polynomial.C (starRingEnd ℂ α)) ^ (j - k)

/-- The identity `|αz - conj β|² + |βz + conj α|² = 1 + |z|²` for `|α|² + |β|² = 1`, in the
form of the conformal factor of the Möbius transformation. -/
private lemma one_add_norm_sq_blochMoebius {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {z : ℂ}
    (hz : β * z + starRingEnd ℂ α ≠ 0) :
    1 + ‖(α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α)‖ ^ 2 =
      (1 + ‖z‖ ^ 2) / ‖β * z + starRingEnd ℂ α‖ ^ 2 := by
  have hne : ‖β * z + starRingEnd ℂ α‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz)
  have key : ‖β * z + starRingEnd ℂ α‖ ^ 2 + ‖α * z - starRingEnd ℂ β‖ ^ 2 =
      1 + ‖z‖ ^ 2 := by
    have : ‖β * z + starRingEnd ℂ α‖ ^ 2 + ‖α * z - starRingEnd ℂ β‖ ^ 2 =
        (‖α‖ ^ 2 + ‖β‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [this, h, one_mul]
  rw [norm_div, div_pow, eq_div_iff hne, add_mul, one_mul, div_mul_cancel₀ _ hne, key]

/-- The Möbius transformation `z ↦ (αz - conj β) / (βz + conj α)` preserves the spherical
measure. -/
theorem measurePreserving_blochMoebius {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    MeasurePreserving (fun z : ℂ ↦ (α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α))
      sphericalMeasure sphericalMeasure := by
  set φ : ℂ → ℂ := fun z ↦ (α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α) with hφ
  have hφm : Measurable φ := by fun_prop
  refine ⟨hφm, ?_⟩
  have hunit : α * starRingEnd ℂ α + β * starRingEnd ℂ β = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast h
  have hα : α = 0 → β ≠ 0 := fun ha hb ↦ by simp [ha, hb] at hunit
  set s : Set ℂ := {z | β * z + starRingEnd ℂ α ≠ 0} with hs
  have hsm : MeasurableSet s :=
    (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have hsc : volume sᶜ = 0 := by
    refine Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) _
    simp only [hs, mem_compl_iff, mem_ofPred_eq, not_not] at hx hy
    by_cases hb : β = 0
    · have ha : starRingEnd ℂ α = 0 := by simpa [hb] using hx
      exact absurd hb (hα ((map_eq_zero _).1 ha))
    · exact mul_left_cancel₀ hb (add_right_cancel (hx.trans hy.symm))
  have htc : volume (φ '' s)ᶜ = 0 := by
    have hsub : (φ '' s)ᶜ ⊆ {w | α - β * w = 0} := by
      intro w hw
      by_contra hne
      refine hw ⟨(starRingEnd ℂ α * w + starRingEnd ℂ β) / (α - β * w), ?_, ?_⟩
      all_goals
        have hb : β * ((starRingEnd ℂ α * w + starRingEnd ℂ β) / (α - β * w)) +
            starRingEnd ℂ α = (α - β * w)⁻¹ := by
          field_simp [show α - β * w ≠ 0 from hne]
          linear_combination hunit
      · change β * _ + _ ≠ 0
        rw [hb]
        exact inv_ne_zero hne
      · have ha : α * ((starRingEnd ℂ α * w + starRingEnd ℂ β) / (α - β * w)) -
            starRingEnd ℂ β = w * (α - β * w)⁻¹ := by
          rw [mul_div_assoc', div_sub' (show α - β * w ≠ 0 from hne), div_eq_mul_inv]
          congr 1
          linear_combination w * hunit
        simp only [hφ]
        rw [ha, hb, mul_div_cancel_right₀ _ (inv_ne_zero hne)]
    refine measure_mono_null hsub (Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) _)
    simp only [mem_ofPred_eq, sub_eq_zero] at hx hy
    by_cases hb : β = 0
    · have ha : α = 0 := by simpa [hb] using hx
      exact absurd hb (hα ha)
    · exact mul_left_cancel₀ hb (hx.symm.trans hy)
  have hderiv : ∀ z ∈ s, HasDerivAt φ ((β * z + starRingEnd ℂ α) ^ 2)⁻¹ z := by
    intro z hz
    refine ((((hasDerivAt_id z).const_mul α).sub_const _).fun_div
      (((hasDerivAt_id z).const_mul β).add_const _) hz).congr_deriv ?_
    simp only [id_eq]
    rw [inv_eq_one_div]
    congr 1
    linear_combination hunit
  have hinj : InjOn φ s := by
    intro x hx y hy hxy
    simp only [hφ] at hxy
    rw [div_eq_div_iff hx hy] at hxy
    linear_combination hxy - (x - y) * hunit
  ext A hA
  rw [Measure.map_apply hφm hA]
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ with hw
  have hsph : ∀ B, MeasurableSet B → sphericalMeasure B = ∫⁻ z, B.indicator w z := fun B hB ↦ by
    rw [sphericalMeasure, withDensity_apply _ hB, lintegral_indicator hB]
  have hres : ∀ t : Set ℂ, volume tᶜ = 0 → ∀ g : ℂ → ℝ≥0∞, ∫⁻ z in t, g z = ∫⁻ z, g z :=
    fun t ht g ↦ by
      rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z, z ∈ t from MeasureTheory.mem_ae_iff.2 ht)]
  rw [hsph A hA, hsph _ (hφm hA), ← hres s hsc, ← hres (φ '' s) htc (A.indicator w),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsm
      (fun z hz ↦ ((hderiv z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hsm fun z hz ↦ ?_
  have hdet : ∀ d : ℂ, ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det =
      ‖d‖ ^ 2 := fun d ↦ by
    have : (ContinuousLinearMap.toSpanSingleton ℂ d : ℂ →ₗ[ℂ] ℂ).det = d := by
      rw [← LinearMap.det_toMatrix (Basis.singleton (Fin 1) ℂ), Matrix.det_fin_one,
        LinearMap.toMatrix_apply]
      simp
    change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ d : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)
      = _
    rw [LinearMap.det_restrictScalars, this, Algebra.norm_complex_apply, Complex.sq_norm]
  have hind : (φ ⁻¹' A).indicator w z = A.indicator (fun _ ↦ w z) (φ z) := by
    by_cases hzA : φ z ∈ A <;> simp [hzA]
  rw [hdet, abs_of_nonneg (by positivity), hind]
  by_cases hzA : φ z ∈ A
  swap
  · simp [hzA]
  rw [indicator_of_mem hzA, indicator_of_mem hzA, hw]
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : 1 + ‖φ z‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖β * z + starRingEnd ℂ α‖ ^ 2 :=
    one_add_norm_sq_blochMoebius h hz
  have h2 : ‖β * z + starRingEnd ℂ α‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [h1, norm_inv, norm_pow]
  field_simp

/-- `T f(z) = (βz + conj α)^j f(φ(z))`, where `φ` is the Möbius transformation. -/
theorem eval_blochShift {j : ℕ} {α β : ℂ} {f : Polynomial ℂ} (hf : f.natDegree ≤ j) {z : ℂ}
    (hz : β * z + starRingEnd ℂ α ≠ 0) :
    (blochShift j α β f).eval z = (β * z + starRingEnd ℂ α) ^ j *
      f.eval ((α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α)) := by
  rw [blochShift, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X]
  generalize β * z + starRingEnd ℂ α = b at hz ⊢
  generalize α * z - starRingEnd ℂ β = a
  have hbj : b ^ j = b ^ k * b ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' hkj]
  have ha : a ^ k = b ^ k * (a / b) ^ k := by rw [← mul_pow, mul_div_cancel₀ _ hz]
  rw [hbj, ha]
  ring

/-- `|T f|`, with the weight, is `|f|`, with the weight, at the image point. -/
theorem blochDensity_blochShift {j : ℕ} {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (p : ℝ)
    {f : Polynomial ℂ} (hf : f.natDegree ≤ j) {z : ℂ} (hz : β * z + starRingEnd ℂ α ≠ 0) :
    blochDensity j p (blochShift j α β f) z =
      blochDensity j p f ((α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α)) := by
  have hb : 0 < ‖β * z + starRingEnd ℂ α‖ := norm_pos_iff.2 hz
  have hpow : (‖β * z + starRingEnd ℂ α‖ ^ 2) ^ ((j : ℝ) / 2) =
      ‖β * z + starRingEnd ℂ α‖ ^ j := by
    rw [← Real.rpow_natCast_mul hb.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  unfold blochDensity
  rw [eval_blochShift hf hz, norm_mul, norm_pow, one_add_norm_sq_blochMoebius h hz]
  congr 1
  rw [Real.div_rpow (x := 1 + ‖z‖ ^ 2) (by positivity) (sq_nonneg _), hpow]
  field_simp

/-! ### The operator `blochShift` -/

/-- `blochShift` does not increase the degree bound `j`. -/
theorem natDegree_blochShift_le (j : ℕ) (α β : ℂ) (f : Polynomial ℂ) :
    (blochShift j α β f).natDegree ≤ j := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (Polynomial.C α * Polynomial.X - Polynomial.C (starRingEnd ℂ β)).natDegree ≤ 1 := by
    compute_degree
  have h2 : (Polynomial.C β * Polynomial.X + Polynomial.C (starRingEnd ℂ α)).natDegree ≤ 1 := by
    compute_degree
  refine Polynomial.natDegree_mul_le.trans ?_
  have h3 := (Polynomial.natDegree_C_mul_le (f.coeff k) _).trans
    (Polynomial.natDegree_pow_le_of_le k h1)
  have h4 := Polynomial.natDegree_pow_le_of_le (j - k) h2
  omega

/-- The coefficient of `z^j` in `T f`, at `α = aβ`, is `β^j f(a)`. -/
theorem coeff_blochShift_top {j : ℕ} {β a : ℂ} {f : Polynomial ℂ} (hf : f.natDegree ≤ j) :
    (blochShift j (a * β) β f).coeff j = β ^ j * f.eval a := by
  rw [blochShift, Polynomial.finsetSum_coeff,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (Polynomial.C (a * β) * Polynomial.X -
      Polynomial.C (starRingEnd ℂ β)).natDegree ≤ 1 := by compute_degree
  have h2 : (Polynomial.C β * Polynomial.X +
      Polynomial.C (starRingEnd ℂ (a * β))).natDegree ≤ 1 := by compute_degree
  have h3 := Polynomial.natDegree_pow_le_of_le k h1
  have h4 := Polynomial.natDegree_pow_le_of_le (j - k) h2
  have h5 := Polynomial.coeff_mul_add_eq_of_natDegree_le h3 h4
  rw [mul_one, mul_one, Nat.add_sub_cancel' hk'] at h5
  have h6 := Polynomial.coeff_pow_of_natDegree_le (m := k) h1
  have h7 := Polynomial.coeff_pow_of_natDegree_le (m := j - k) h2
  rw [mul_one] at h6 h7
  rw [mul_assoc, Polynomial.coeff_C_mul, h5, h6, h7]
  have e : β ^ j = β ^ k * β ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_succ, ite_true, sub_zero, add_zero]
  rw [mul_pow, e]
  ring

/-- `T f` is not zero if `f` is not zero. -/
theorem blochShift_ne_zero {j : ℕ} {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {f : Polynomial ℂ}
    (hf : f.natDegree ≤ j) (hf0 : f ≠ 0) : blochShift j α β f ≠ 0 := by
  intro h0
  apply hf0
  have hunit : α * starRingEnd ℂ α + β * starRingEnd ℂ β = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast h
  refine Polynomial.eq_zero_of_infinite_isRoot f ?_
  -- `f` vanishes on the image of the Möbius transformation.
  set φ : ℂ → ℂ := fun z ↦ (α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α)
  set s : Set ℂ := {z | β * z + starRingEnd ℂ α ≠ 0}
  have hs : s.Infinite := by
    have : sᶜ.Subsingleton := by
      intro x hx y hy
      simp only [s, mem_compl_iff, mem_ofPred_eq, not_not] at hx hy
      by_cases hb : β = 0
      · have ha : starRingEnd ℂ α = 0 := by simpa [hb] using hx
        rw [ha, hb] at hunit
        simp at hunit
      · exact mul_left_cancel₀ hb (add_right_cancel (hx.trans hy.symm))
    simpa using this.finite.infinite_compl
  have hinj : InjOn φ s := by
    intro x hx y hy hxy
    simp only [φ] at hxy
    rw [div_eq_div_iff hx hy] at hxy
    linear_combination hxy - (x - y) * hunit
  refine (hs.image hinj).mono ?_
  rintro w ⟨z, hz, rfl⟩
  have := eval_blochShift hf (α := α) (β := β) hz
  rw [h0, Polynomial.eval_zero, eq_comm, mul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ hz)

/-- `blochLog` is measurable. -/
theorem measurable_blochLog (j : ℕ) (f : Polynomial ℂ) : Measurable (blochLog j f) := by
  unfold blochLog
  exact (Real.measurable_log.comp f.continuous.measurable.norm).sub (by fun_prop)

/-- The spherical measure is absolutely continuous with respect to Lebesgue measure. -/
private lemma sphericalMeasure_finite_null {s : Set ℂ} (hs : s.Finite) : sphericalMeasure s = 0 :=
  withDensity_absolutelyContinuous _ _ (hs.measure_zero _)

/-- `log |T f|`, with the weight, is `log |f|`, with the weight, at the image point, a.e. -/
theorem blochLog_blochShift_ae {j : ℕ} {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    {f : Polynomial ℂ} (hf : f.natDegree ≤ j) (hf0 : f ≠ 0) :
    blochLog j (blochShift j α β f) =ᵐ[sphericalMeasure]
      fun z ↦ blochLog j f ((α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α)) := by
  have hunit : α * starRingEnd ℂ α + β * starRingEnd ℂ β = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj']
    exact_mod_cast h
  have hb : {z : ℂ | β * z + starRingEnd ℂ α = 0}.Finite := by
    refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
    simp only [mem_ofPred_eq] at hx hy
    by_cases hb : β = 0
    · have ha : starRingEnd ℂ α = 0 := by simpa [hb] using hx
      rw [ha, hb] at hunit
      simp at hunit
    · exact mul_left_cancel₀ hb (add_right_cancel (hx.trans hy.symm))
  have hz := Polynomial.finite_setOfPred_isRoot (blochShift_ne_zero h hf hf0)
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine measure_mono_null (fun z hz' ↦ ?_) (sphericalMeasure_finite_null (hb.union hz))
  by_contra hmem
  rw [mem_union, not_or] at hmem
  obtain ⟨h1, h2⟩ := hmem
  replace h1 : β * z + starRingEnd ℂ α ≠ 0 := h1
  replace h2 : (blochShift j α β f).eval z ≠ 0 := h2
  refine hz' ?_
  rw [eval_blochShift hf h1] at h2
  have h3 := right_ne_zero_of_mul h2
  have hn : ‖β * z + starRingEnd ℂ α‖ ≠ 0 := norm_ne_zero_iff.2 h1
  unfold blochLog
  rw [eval_blochShift hf h1, norm_mul, norm_pow, one_add_norm_sq_blochMoebius h h1,
    Real.log_mul (pow_ne_zero _ hn) (norm_ne_zero_iff.2 h3), Real.log_pow,
    Real.log_div (by positivity) (pow_ne_zero _ hn), Real.log_pow]
  push_cast
  ring

/-! ### Derivatives along lines in `ℝ³` -/

/-- The second derivative in the direction `v` is the second derivative along the line. -/
private lemma iteratedFDeriv_two_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {x v : E} (hh : ContDiffAt ℝ 2 h x) {g g' : ℝ → ℝ} {d : ℝ}
    (hg : (fun t ↦ h (x + t • v)) =ᶠ[𝓝 0] g) (hg' : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t)
    (hd : HasDerivAt g' d 0) : iteratedFDeriv ℝ 2 h x ![v, v] = d := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    exact (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul _ _)
  have hcont : Tendsto (fun s : ℝ ↦ x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using (hline 0).continuousAt.tendsto
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (x + t • v) :=
    hcont.eventually ((hh.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp))
  have h1 : (fun t ↦ fderiv ℝ h (x + t • v) v) =ᶠ[𝓝 0] g' := by
    filter_upwards [hdiff, hg', hg.eventuallyEq_nhds] with t ht htg hte
    exact ((ht.hasFDerivAt.comp_hasDerivAt t (hline t)).congr_of_eventuallyEq hte.symm).unique htg
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ h (x + t • v))
      (fderiv ℝ (fderiv ℝ h) x v) 0 := by
    have h20 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := fderiv ℝ h) (f := fun s : ℝ ↦ x + s • v)
      0 h20 (hline 0)
  have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ h (x + t • v) v)
      (fderiv ℝ (fderiv ℝ h) x v v) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 :)
  rw [iteratedFDeriv_two_apply]
  exact (h3.congr_of_eventuallyEq h1.symm).unique hd

/-- The derivative of `log ‖g‖` along a curve. -/
private lemma hasDerivAt_log_norm {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t)
    (h0 : g t ≠ 0) : HasDerivAt (fun s ↦ Real.log ‖g s‖) (g' / g t).re t := by
  have hn : ‖g t‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
  have h := (hg.norm_sq.log hn).div_const 2
  have he : (fun s ↦ Real.log ‖g s‖) = fun s ↦ Real.log (‖g s‖ ^ 2) / 2 := by
    funext s
    rw [Real.log_pow]
    push_cast
    ring
  rw [he]
  refine h.congr_deriv ?_
  rw [Complex.inner, Complex.div_re, Complex.sq_norm, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The stereographic coordinate, extended to `ℝ³` as a function homogeneous of degree `0`. -/
private noncomputable def stereoCoord (x : ℝ³) : ℂ :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / ((‖x‖ - x 2 : ℝ) : ℂ)

/-- The extension of `u ∘ z` to `ℝ³` as a function homogeneous of degree `0`. -/
private noncomputable def blochAmbient (j : ℕ) (f : Polynomial ℂ) (x : ℝ³) : ℝ :=
  Real.log ‖f.eval (stereoCoord x)‖ +
    (j : ℝ) / 2 * (Real.log (‖x‖ - x 2) - Real.log ‖x‖ - Real.log 2)

private lemma contDiffAt_blochAmbient (j : ℕ) (f : Polynomial ℂ) {x : ℝ³} (hx : x ≠ 0)
    (hD : ‖x‖ - x 2 ≠ 0) (hf : f.eval (stereoCoord x) ≠ 0) :
    ContDiffAt ℝ 2 (blochAmbient j f) x := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y : ℝ³ ↦ y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hn : ContDiffAt ℝ 2 (fun y : ℝ³ ↦ ‖y‖) x := contDiffAt_norm ℝ hx
  have hDc : ContDiffAt ℝ 2 (fun y : ℝ³ ↦ ‖y‖ - y 2) x := hn.sub (hc 2)
  have hofReal : ∀ g : ℝ³ → ℝ, ContDiffAt ℝ 2 g x → ContDiffAt ℝ 2 (fun y ↦ (g y : ℂ)) x :=
    fun g hg ↦ Complex.ofRealCLM.contDiff.contDiffAt.comp x hg
  have hw : ContDiffAt ℝ 2 stereoCoord x := by
    unfold stereoCoord
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
    exact ((hofReal _ (hc 0)).add ((hofReal _ (hc 1)).mul contDiffAt_const)).mul
      (hofReal _ (hDc.inv hD))
  have hP : ContDiff ℝ 2 fun z : ℂ ↦ f.eval z := by
    have := (f.contDiff_aeval (𝕜 := ℂ) 2).restrict_scalars ℝ
    simpa only [Polynomial.coe_aeval_eq_eval] using this
  unfold blochAmbient
  exact (((hP.contDiffAt.comp x hw).norm ℝ hf).log (norm_ne_zero_iff.2 hf)).add
    (contDiffAt_const.mul (((hDc.log hD).sub (hn.log (norm_ne_zero_iff.2 hx))).sub
      contDiffAt_const))

private lemma hasDerivAt_norm_line (x v : ℝ³) {t : ℝ} (ht : ‖x + t • v‖ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • v‖) (inner ℝ (x + t • v) v / ‖x + t • v‖) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t :=
    (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul _ _)
  have h := hline.norm_sq.sqrt (pow_ne_zero 2 ht)
  have he : (fun s : ℝ ↦ √(‖x + s • v‖ ^ 2)) = fun s ↦ ‖x + s • v‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [he] at h
  refine h.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero]

private lemma hasDerivAt_inner_div_norm_line {x : ℝ³} (hx : ‖x‖ = 1) (v : ℝ³) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (x + t • v) v / ‖x + t • v‖)
      (‖v‖ ^ 2 - (inner ℝ x v) ^ 2) 0 := by
  have h0 : ‖x + (0 : ℝ) • v‖ ≠ 0 := by simp [hx]
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).congr_deriv (one_smul _ _)
  have h1 : HasDerivAt (fun t : ℝ ↦ inner ℝ (x + t • v) v) (‖v‖ ^ 2) 0 := by
    simpa using hline.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  refine (h1.fun_div (hasDerivAt_norm_line x v h0) h0).congr_deriv ?_
  simp only [zero_smul, add_zero, hx]
  ring

/-- The second derivative of `blochAmbient` in the direction `v`, at a point of the sphere. -/
private lemma iteratedFDeriv_blochAmbient (j : ℕ) (f : Polynomial ℂ) {x : ℝ³} (hx : ‖x‖ = 1)
    (hD : 1 - x 2 ≠ 0) (hf : f.eval (stereoCoord x) ≠ 0) (v : ℝ³) {N n : ℂ} {D D' r' r'' : ℝ}
    (hN : N = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I) (hn : n = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I)
    (hDe : D = 1 - x 2) (hr' : r' = inner ℝ x v) (hD' : D' = r' - v 2)
    (hr'' : r'' = ‖v‖ ^ 2 - r' ^ 2) :
    iteratedFDeriv ℝ 2 (blochAmbient j f) x ![v, v] =
      (deriv (fun z ↦ f.derivative.eval z / f.eval z) (stereoCoord x) *
          ((n * D - N * D') / (D : ℂ) ^ 2) ^ 2 +
        f.derivative.eval (stereoCoord x) / f.eval (stereoCoord x) *
          (-(N * r'') / (D : ℂ) ^ 2 - 2 * n * D' / (D : ℂ) ^ 2 +
            2 * N * (D' : ℂ) ^ 2 / (D : ℂ) ^ 3)).re +
      (j : ℝ) / 2 * ((r'' * D - D' ^ 2) / D ^ 2 - (r'' - r' ^ 2)) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hwx : stereoCoord x = N / (D : ℂ) := by
    rw [stereoCoord, hx, hN, hDe]
  have hD0 : D ≠ 0 := hDe ▸ hD
  set γ : ℝ → ℝ³ := fun t ↦ x + t • v with hγ
  set r : ℝ → ℝ := fun t ↦ ‖γ t‖ with hr
  set R : ℝ → ℝ := fun t ↦ inner ℝ (γ t) v / r t with hR
  set Dt : ℝ → ℝ := fun t ↦ r t - (x 2 + t * v 2) with hDt
  set Nt : ℝ → ℂ := fun t ↦ N + (t : ℂ) * n with hNt
  set w : ℝ → ℂ := fun t ↦ Nt t / (Dt t : ℂ) with hw
  set w' : ℝ → ℂ := fun t ↦ (n * Dt t - Nt t * ((R t - v 2 : ℝ) : ℂ)) / (Dt t : ℂ) ^ 2 with hw'
  have hγ0 : γ 0 = x := by simp [hγ]
  have hr0 : r 0 = 1 := by simp [hr, hγ0, hx]
  have hR0 : R 0 = r' := by simp [hR, hγ0, hr0, hr']
  have hDt0 : Dt 0 = D := by simp [hDt, hr0, hDe]
  have hNt0 : Nt 0 = N := by simp [hNt]
  have hw0 : w 0 = stereoCoord x := by simp [hw, hNt0, hDt0, hwx]
  have hrc : Continuous r := by fun_prop
  have hDc : Continuous Dt := by fun_prop
  have hr_ne : ∀ᶠ t in 𝓝 (0 : ℝ), r t ≠ 0 := hrc.continuousAt.eventually_ne (by simp [hr0])
  have hD_ne : ∀ᶠ t in 𝓝 (0 : ℝ), Dt t ≠ 0 := hDc.continuousAt.eventually_ne (by rwa [hDt0])
  have hwc : ContinuousAt w 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [hDt0]
    exact_mod_cast hD0
  have hf_ne : ∀ᶠ t in 𝓝 (0 : ℝ), f.eval (w t) ≠ 0 :=
    (f.continuous.continuousAt.comp hwc).eventually_ne (by simpa [hw0] using hf)
  have hrd : ∀ t, r t ≠ 0 → HasDerivAt r (R t) t := fun t ht ↦ hasDerivAt_norm_line x v ht
  have hDd : ∀ t, r t ≠ 0 → HasDerivAt Dt (R t - v 2) t := fun t ht ↦ by
    simpa using (hrd t ht).fun_sub (((hasDerivAt_id t).mul_const (v 2)).const_add (x 2))
  have hNd : ∀ t, HasDerivAt Nt n t := fun t ↦ by
    exact ((((hasDerivAt_id t).ofReal_comp).mul_const n).const_add N).congr_deriv (by simp)
  have hwd : ∀ t, r t ≠ 0 → Dt t ≠ 0 → HasDerivAt w (w' t) t := fun t ht htD ↦
    (hNd t).fun_div (hDd t ht).ofReal_comp (by exact_mod_cast htD)
  have hRd : HasDerivAt R r'' 0 := by
    rw [hr'', hr']
    exact hasDerivAt_inner_div_norm_line hx v
  have hr00 : r 0 ≠ 0 := by simp [hr0]
  have hD00 : Dt 0 ≠ 0 := by rwa [hDt0]
  have hC00 : (Dt 0 : ℂ) ≠ 0 := by exact_mod_cast hD00
  set Q : ℂ → ℂ := fun z ↦ f.derivative.eval z / f.eval z with hQ
  have hQd : HasDerivAt Q (deriv Q (stereoCoord x)) (w 0) := by
    rw [hw0]
    exact (f.derivative.differentiableAt.div f.differentiableAt hf).hasDerivAt
  refine iteratedFDeriv_two_eq_of_line
    (contDiffAt_blochAmbient j f hx0 (by rwa [hx]) hf)
    (g := fun t ↦ Real.log ‖f.eval (w t)‖ +
      (j : ℝ) / 2 * (Real.log (Dt t) - Real.log (r t) - Real.log 2))
    (g' := fun t ↦ (Q (w t) * w' t).re + (j : ℝ) / 2 * ((R t - v 2) / Dt t - R t / r t))
    (Eventually.of_forall fun t ↦ ?_) ?_ ?_
  · have hwt : stereoCoord (γ t) = w t := by
      simp only [stereoCoord, hw, hNt, hDt, hr, hN, hn, hγ, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      push_cast
      ring
    change blochAmbient j f (γ t) = _
    rw [blochAmbient, hwt]
    simp only [hDt, hr, hγ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · filter_upwards [hr_ne, hD_ne, hf_ne] with t h1 h2 h3
    have hL := hasDerivAt_log_norm
      ((f.hasDerivAt (w t)).comp t (hwd t h1 h2)) h3
    refine (hL.add ((((hDd t h1).log h2).sub ((hrd t h1).log h1)).sub_const _ |>.const_mul
      ((j : ℝ) / 2))).congr_deriv ?_
    rw [Function.comp_apply, hQ]
    ring_nf
  · have hw'd : HasDerivAt w' (-(N * r'') / (D : ℂ) ^ 2 - 2 * n * D' / (D : ℂ) ^ 2 +
        2 * N * (D' : ℂ) ^ 2 / (D : ℂ) ^ 3) 0 := by
      have h1 := (((hDd 0 hr00).ofReal_comp.const_mul n).fun_sub
        ((hNd 0).fun_mul (hRd.sub_const (v 2)).ofReal_comp)).fun_div
        ((hDd 0 hr00).ofReal_comp.fun_pow 2) (pow_ne_zero 2 hC00)
      refine h1.congr_deriv ?_
      have hC : (D : ℂ) ≠ 0 := by exact_mod_cast hD0
      rw [hR0, ← hD', hDt0, hNt0]
      field_simp
      push_cast
      ring
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hQd.comp (0 : ℝ) (hwd 0 hr00 hD00)).fun_mul hw'd)
    have h2 := (((hRd.sub_const (v 2)).fun_div (hDd 0 hr00) hD00).fun_sub
      (hRd.fun_div (hrd 0 hr00) hr00)).const_mul ((j : ℝ) / 2)
    refine (h1.add h2).congr_deriv ?_
    have e1 : w' 0 = (n * D - N * D') / (D : ℂ) ^ 2 := by
      simp only [hw', hDt0, hNt0, hR0, hD']
    simp only [Complex.reCLM_apply, Function.comp_apply, e1, hw0, hR0, hDt0, hr0, ← hD', hQ]
    ring_nf

/-- `Δ u = -j/2` on the sphere, at the points where `u` is smooth. -/
private lemma laplaceBeltrami_blochAmbient (j : ℕ) (f : Polynomial ℂ)
    (p : Metric.sphere (0 : ℝ³) 1) (hD : 1 - p.val 2 ≠ 0)
    (hf : f.eval (stereoCoord p) ≠ 0) :
    laplaceBeltrami (𝓡 2) (blochAmbient j f ∘ (↑) : Metric.sphere (0 : ℝ³) 1 → ℝ) p =
      -((j : ℝ) / 2) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hx : ‖(p : ℝ³)‖ = 1 := norm_eq_of_mem_sphere p
  have hx0 : (p : ℝ³) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hF := contDiffAt_blochAmbient j f hx0 (by rwa [hx]) hf
  rw [laplaceBeltrami_comp_coe_sphere_of_smul (n := 2) (μ := 0) hF
    (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t (ht : 0 < t) ↦ by
      have hn : ‖t • (p : ℝ³)‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hx, mul_one]
      have hsub : t - t * p.val 2 = t * (1 - p.val 2) := by ring
      have hw : stereoCoord (t • (p : ℝ³)) = stereoCoord p := by
        simp only [stereoCoord, hn, hx, PiLp.smul_apply, smul_eq_mul, hsub]
        push_cast
        rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ (by exact_mod_cast ht.ne')]
      simp only [blochAmbient, hw, hn, hx, PiLp.smul_apply, smul_eq_mul, hsub,
        Real.log_mul ht.ne' hD, Real.log_one, Real.rpow_zero, one_mul]
      ring)]
  rw [zero_mul, zero_mul, sub_zero,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (blochAmbient j f) (EuclideanSpace.basisFun (Fin 3) ℝ)) (p : ℝ³)]
  have hsum : (p.val 0) ^ 2 + (p.val 1) ^ 2 + (p.val 2) ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (p : ℝ³)
    rw [hx, Fin.sum_univ_three, one_pow] at h
    exact h.symm
  have key := fun i : Fin 3 ↦ iteratedFDeriv_blochAmbient j f hx hD hf
    (EuclideanSpace.basisFun (Fin 3) ℝ i) rfl rfl rfl rfl rfl rfl
  rw [Fin.sum_univ_three, key 0, key 1, key 2]
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    PiLp.single_apply, PiLp.norm_single]
  simp only [Fin.reduceEq, ite_true, ite_false, norm_one, one_pow, Complex.ofReal_one,
    Complex.ofReal_zero, sub_zero, zero_mul, add_zero, zero_add, one_mul]
  have hC : (1 : ℂ) - (p.val 2 : ℂ) ≠ 0 := by exact_mod_cast hD
  have hsumC : (p.val 0 : ℂ) ^ 2 + (p.val 1 : ℂ) ^ 2 + (p.val 2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast hsum
  set N : ℂ := (p.val 0 : ℂ) + (p.val 1 : ℂ) * Complex.I with hN
  set Q := f.derivative.eval (stereoCoord p) / f.eval (stereoCoord p)
  set Q' := deriv (fun z ↦ f.derivative.eval z / f.eval z) (stereoCoord p)
  simp only [conj_trivial]
  push_cast
  set a := p.val 0
  set b := p.val 1
  set c := p.val 2
  -- `Σ (∂ᵢ z)² = 0`.
  have e1 : (((1 - (c : ℂ)) - N * a) / (1 - (c : ℂ)) ^ 2) ^ 2 +
      ((Complex.I * (1 - (c : ℂ)) - N * b) / (1 - (c : ℂ)) ^ 2) ^ 2 +
      ((0 - N * ((c : ℂ) - 1)) / (1 - (c : ℂ)) ^ 2) ^ 2 = 0 := by
    field_simp
    linear_combination (1 - (c : ℂ)) ^ 2 * Complex.I_sq + N ^ 2 * hsumC +
      2 * (1 - (c : ℂ)) * N * hN
  -- `Δ z = 0`.
  have e2 : (-(N * (1 - (a : ℂ) ^ 2)) / (1 - (c : ℂ)) ^ 2 - 2 * 1 * a / (1 - (c : ℂ)) ^ 2 +
        2 * N * (a : ℂ) ^ 2 / (1 - (c : ℂ)) ^ 3) +
      (-(N * (1 - (b : ℂ) ^ 2)) / (1 - (c : ℂ)) ^ 2 -
        2 * Complex.I * b / (1 - (c : ℂ)) ^ 2 + 2 * N * (b : ℂ) ^ 2 / (1 - (c : ℂ)) ^ 3) +
      (-(N * (1 - (c : ℂ) ^ 2)) / (1 - (c : ℂ)) ^ 2 -
        2 * 0 * ((c : ℂ) - 1) / (1 - (c : ℂ)) ^ 2 +
        2 * N * ((c : ℂ) - 1) ^ 2 / (1 - (c : ℂ)) ^ 3) = 0 := by
    field_simp
    linear_combination N * (3 - (c : ℂ)) * hsumC + 2 * (1 - (c : ℂ)) * hN
  -- `Δ log (1 - x₂ / |x|) = -1`.
  have e3 : (((1 - a ^ 2) * (1 - c) - a ^ 2) / (1 - c) ^ 2 - (1 - a ^ 2 - a ^ 2)) +
      (((1 - b ^ 2) * (1 - c) - b ^ 2) / (1 - c) ^ 2 - (1 - b ^ 2 - b ^ 2)) +
      (((1 - c ^ 2) * (1 - c) - (c - 1) ^ 2) / (1 - c) ^ 2 - (1 - c ^ 2 - c ^ 2)) = -1 := by
    field_simp
    linear_combination (2 * (1 - c) ^ 2 - (1 - c) - 1) * hsum
  have e4 := congrArg₂ (fun x y ↦ (Q' * x + Q * y).re) e1 e2
  simp only [mul_zero, add_zero, Complex.zero_re, mul_add, Complex.add_re] at e4 ⊢
  linear_combination e4 + (j : ℝ) / 2 * e3

/-! ### The crossing property -/

/-- The stereographic coordinate `x ↦ (x₀ + i x₁) / (1 - x₂)` on the unit sphere. -/
private noncomputable def stereoSphere (x : Metric.sphere (0 : ℝ³) 1) : ℂ :=
  ((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) / (1 - (x.val 2 : ℂ))

private lemma stereoCoord_eq_stereoSphere (x : Metric.sphere (0 : ℝ³) 1) :
    stereoCoord x = stereoSphere x := by
  rw [stereoCoord, stereoSphere, norm_eq_of_mem_sphere x]
  push_cast
  rfl

/-- `1 + |z|² = 2 / (1 - x₂)` in stereographic coordinates. -/
private lemma one_add_norm_sq_stereoSphere (x : Metric.sphere (0 : ℝ³) 1) (hx : 1 - x.val 2 ≠ 0) :
    1 + ‖stereoSphere x‖ ^ 2 = 2 / (1 - x.val 2) := by
  have hsum : (x.val 0) ^ 2 + (x.val 1) ^ 2 + (x.val 2) ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x.val
    rw [norm_eq_of_mem_sphere x, Fin.sum_univ_three, one_pow] at h
    exact h.symm
  have h1 : ‖stereoSphere x‖ ^ 2 = ((x.val 0) ^ 2 + (x.val 1) ^ 2) / (1 - x.val 2) ^ 2 := by
    rw [stereoSphere, norm_div, div_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [h1]
  field_simp
  linear_combination hsum

private lemma blochAmbient_eq_blochLog (j : ℕ) (f : Polynomial ℂ)
    (x : Metric.sphere (0 : ℝ³) 1) (hx : 1 - x.val 2 ≠ 0) :
    blochAmbient j f x = blochLog j f (stereoSphere x) := by
  rw [blochAmbient, blochLog, stereoCoord_eq_stereoSphere, one_add_norm_sq_stereoSphere x hx,
    norm_eq_of_mem_sphere x, Real.log_one, Real.log_div two_ne_zero hx]
  ring

/-- A polynomial of degree less than `j` is small at infinity, with the weight. -/
theorem norm_eval_mul_rpow_le {j : ℕ} {f : Polynomial ℂ} (hf : f.natDegree < j) (z : ℂ) :
    ‖f.eval z‖ * ((1 + ‖z‖ ^ 2)⁻¹) ^ ((j : ℝ) / 2) ≤
      (∑ k ∈ Finset.range j, ‖f.coeff k‖) * √((1 + ‖z‖ ^ 2)⁻¹) := by
  set A : ℝ := √(1 + ‖z‖ ^ 2) with hA
  have hA1 : 1 ≤ A := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hzA : ‖z‖ ≤ A := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h1 : ‖f.eval z‖ ≤ (∑ k ∈ Finset.range (n + 1), ‖f.coeff k‖) * A ^ n := by
    rw [Polynomial.eval_eq_sum_range' hf, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k hk ↦ ?_
    rw [norm_mul, norm_pow]
    gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) hzA k).trans
      (pow_le_pow_right₀ hA1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have h2 : ((1 + ‖z‖ ^ 2)⁻¹) ^ (((n + 1 : ℕ) : ℝ) / 2) = (A ^ (n + 1))⁻¹ := by
    have e : (1 + ‖z‖ ^ 2) = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [e, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hA0.le, ← Real.rpow_natCast]
    congr 2
    push_cast
    ring
  rw [h2, Real.sqrt_inv, ← hA]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- The function `|f(z)| / (1 + |z|²)^(j/2)` on the sphere, `0` at the pole, is continuous. -/
private lemma continuous_blochSphere {j : ℕ} {f : Polynomial ℂ} (hf : f.natDegree < j) :
    Continuous fun x : Metric.sphere (0 : ℝ³) 1 ↦ if x.val 2 = 1 then 0 else
      ‖f.eval (stereoSphere x)‖ * ((1 - x.val 2) / 2) ^ ((j : ℝ) / 2) := by
  have hc : Continuous fun x : Metric.sphere (0 : ℝ³) 1 ↦ x.val 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtypeVal
  have hc' : ∀ i : Fin 3, Continuous fun x : Metric.sphere (0 : ℝ³) 1 ↦ (x.val i : ℂ) :=
    fun i ↦ Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.val 2 = 1
  swap
  · have hne : ∀ᶠ y : Metric.sphere (0 : ℝ³) 1 in 𝓝 x, y.val 2 ≠ 1 :=
      hc.continuousAt.eventually_ne hx
    have hz : ContinuousAt stereoSphere x := by
      refine ContinuousAt.div ((hc' 0).add ((hc' 1).mul continuous_const)).continuousAt
        (continuous_const.sub (hc' 2)).continuousAt ?_
      rw [sub_ne_zero]
      exact_mod_cast Ne.symm hx
    have h : ContinuousAt (fun y : Metric.sphere (0 : ℝ³) 1 ↦
        ‖f.eval (stereoSphere y)‖ * ((1 - y.val 2) / 2) ^ ((j : ℝ) / 2)) x :=
      (f.continuous.continuousAt.comp hz).norm.mul
        (((continuous_const.sub hc).div_const 2).continuousAt.rpow_const
          (Or.inr (by positivity)))
    refine h.congr (hne.mono fun y hy ↦ ?_)
    simp only [hy, ite_false]
  · have h0 : Tendsto (fun y : Metric.sphere (0 : ℝ³) 1 ↦
        (∑ k ∈ Finset.range j, ‖f.coeff k‖) * √((1 - y.val 2) / 2)) (𝓝 x) (𝓝 0) := by
      have := ((((continuous_const (y := (1 : ℝ))).sub hc).div_const 2).sqrt.const_mul
        (∑ k ∈ Finset.range j, ‖f.coeff k‖)).tendsto x
      simpa [hx] using this
    rw [ContinuousAt, ite_eq_left hx]
    have hle : ∀ y : Metric.sphere (0 : ℝ³) 1, y.val 2 ≤ 1 := fun y ↦ by
      have h := PiLp.norm_apply_le y.val 2
      rw [norm_eq_of_mem_sphere y] at h
      exact (le_abs_self _).trans h
    refine squeeze_zero (fun y ↦ ?_) (fun y ↦ ?_) h0
    · split_ifs
      · exact le_rfl
      · have := hle y
        exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
    · split_ifs with hy
      · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)
      · have hy' : 1 - y.val 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
        have e : (1 - y.val 2) / 2 = (1 + ‖stereoSphere y‖ ^ 2)⁻¹ := by
          rw [one_add_norm_sq_stereoSphere y hy', inv_div]
        rw [e]
        exact norm_eval_mul_rpow_le hf _

/-- The assumptions of Theorem 1.2 for `u ∘ z` on the sphere, if `deg f < j`. -/
private lemma isSuperlevelAdmissible_blochAmbient {j : ℕ} {f : Polynomial ℂ}
    (hf : f.natDegree < j) :
    IsSuperlevelAdmissible (𝓡 2) (blochAmbient j f ∘ (↑) : Metric.sphere (0 : ℝ³) 1 → ℝ)
      {x | x.val 2 ≠ 1 ∧ f.eval (stereoSphere x) ≠ 0} ⊥ ((j : ℝ) / 2) := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set g : Metric.sphere (0 : ℝ³) 1 → ℝ := fun x ↦ if x.val 2 = 1 then 0 else
    ‖f.eval (stereoSphere x)‖ * ((1 - x.val 2) / 2) ^ ((j : ℝ) / 2) with hg
  have hgc : Continuous g := continuous_blochSphere hf
  have hD : ∀ x : Metric.sphere (0 : ℝ³) 1, x.val 2 ≠ 1 → 1 - x.val 2 ≠ 0 :=
    fun x hx ↦ sub_ne_zero.2 (Ne.symm hx)
  have hpos : ∀ x : Metric.sphere (0 : ℝ³) 1, x.val 2 ≠ 1 → f.eval (stereoSphere x) ≠ 0 →
      0 < g x ∧ Real.log (g x) = blochAmbient j f x := by
    intro x hx hfx
    have hlt : 0 < (1 - x.val 2) / 2 := by
      have h := PiLp.norm_apply_le x.val 2
      rw [norm_eq_of_mem_sphere x] at h
      have := lt_of_le_of_ne ((le_abs_self _).trans h) hx
      linarith
    have hn : 0 < ‖f.eval (stereoSphere x)‖ := norm_pos_iff.2 hfx
    simp only [hg, ite_eq_right hx]
    refine ⟨mul_pos hn (Real.rpow_pos_of_pos hlt _), ?_⟩
    rw [Real.log_mul hn.ne' (Real.rpow_pos_of_pos hlt _).ne', Real.log_rpow hlt,
      Real.log_div (hD x hx) two_ne_zero, blochAmbient, stereoCoord_eq_stereoSphere,
      norm_eq_of_mem_sphere x, Real.log_one]
    ring
  have hset : ∀ t : ℝ, {x ∈ {x : Metric.sphere (0 : ℝ³) 1 |
      x.val 2 ≠ 1 ∧ f.eval (stereoSphere x) ≠ 0} | t ≤ (blochAmbient j f ∘ (↑)) x} =
      {x | Real.exp t ≤ g x} := by
    intro t
    ext x
    simp only [mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨⟨hx, hfx⟩, ht⟩
      obtain ⟨h1, h2⟩ := hpos x hx hfx
      rwa [← Real.le_log_iff_exp_le h1, h2]
    · intro ht
      have h0 : 0 < g x := (Real.exp_pos t).trans_le ht
      have hx : x.val 2 ≠ 1 := fun h ↦ by simp [hg, h] at h0
      have hfx : f.eval (stereoSphere x) ≠ 0 := fun h ↦ by simp [hg, h] at h0
      exact ⟨⟨hx, hfx⟩, (hpos x hx hfx).2 ▸ (Real.le_log_iff_exp_le h0).2 ht⟩
  have hopen : IsOpen {x : Metric.sphere (0 : ℝ³) 1 |
      x.val 2 ≠ 1 ∧ f.eval (stereoSphere x) ≠ 0} := by
    have : {x : Metric.sphere (0 : ℝ³) 1 | x.val 2 ≠ 1 ∧ f.eval (stereoSphere x) ≠ 0} =
        {x | g x ≠ 0} := by
      ext x
      simp only [mem_ofPred_eq]
      refine ⟨fun h ↦ (hpos x h.1 h.2).1.ne', fun h ↦ ⟨fun hx ↦ ?_, fun hfx ↦ ?_⟩⟩
      · exact h (by simp [hg, hx])
      · exact h (by simp [hg, hfx])
    rw [this]
    exact isOpen_ne_fun hgc continuous_const
  have hsmooth : ∀ x : Metric.sphere (0 : ℝ³) 1, x.val 2 ≠ 1 → f.eval (stereoSphere x) ≠ 0 →
      ContDiffAt ℝ 2 (blochAmbient j f) x := fun x hx hfx ↦
    contDiffAt_blochAmbient j f (ne_zero_of_mem_unit_sphere x)
      (by rw [norm_eq_of_mem_sphere x]; exact hD x hx) (by rwa [stereoCoord_eq_stereoSphere])
  refine ⟨hopen, fun x hx ↦ ?_, fun t _ ↦ ?_, fun x hx _ ↦ ?_⟩
  · exact ((hsmooth x hx.1 hx.2).contMDiffAt.comp x
      (contMDiff_coe_sphere (m := 2) x)).contMDiffWithinAt
  · rw [hset t]
    exact (isClosed_le continuous_const hgc).isCompact
  · have hfx : f.eval (stereoCoord x) ≠ 0 := by
      rw [stereoCoord_eq_stereoSphere]
      exact hx.2
    rw [laplacian_eq_laplaceBeltrami, laplaceBeltrami_blochAmbient j f x (hD x hx.1) hfx]

/-- The crossing property if `deg f < j`. -/
private lemma singleCrossing_blochLog_of_natDegree_lt {j : ℕ} {f : Polynomial ℂ}
    (hf : f.natDegree < j) (hf0 : f ≠ 0) :
    SingleCrossing sphericalMeasure (blochLog j f) (fun t ↦ 1 - Real.exp (2 * t / j)) 0 := by
  have hj : (0 : ℝ) < j := by exact_mod_cast (Nat.zero_le _).trans_lt hf
  have hzm : Measurable stereoSphere := by
    have hc : ∀ i : Fin 3, Measurable fun x : Metric.sphere (0 : ℝ³) 1 ↦ (x.val i : ℂ) :=
      fun i ↦ Complex.measurable_ofReal.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_subtypeVal)
    exact ((hc 0).add ((hc 1).mul_const _)).div (measurable_const.sub (hc 2))
  set vol := volumeMeasure (𝓡 2) (Metric.sphere (0 : ℝ³) 1) with hvol
  have hmap : ∀ A : Set ℂ, MeasurableSet A →
      vol (stereoSphere ⁻¹' A) = ENNReal.ofReal (4 * Real.pi) * sphericalMeasure A := by
    intro A hA
    rw [hvol, volumeMeasure_eq_riemannianVolume, ← Measure.map_apply hzm hA]
    exact congrArg (fun μ : Measure ℂ ↦ μ A) map_riemannianVolume_sphere_eq
  have huniv : vol univ = ENNReal.ofReal (4 * Real.pi) := by
    simpa using hmap univ MeasurableSet.univ
  set U : Set (Metric.sphere (0 : ℝ³) 1) :=
    {x | x.val 2 ≠ 1 ∧ f.eval (stereoSphere x) ≠ 0} with hU
  have hUc : vol Uᶜ = 0 := by
    have hfin : (insert (0 : ℂ) {w | f.IsRoot w}).Finite :=
      (Polynomial.finite_setOfPred_isRoot hf0).insert 0
    refine measure_mono_null (t := stereoSphere ⁻¹' (insert (0 : ℂ) {w | f.IsRoot w}))
      (fun x hx ↦ ?_) (by rw [hmap _ hfin.measurableSet, sphericalMeasure_finite_null hfin,
        mul_zero])
    by_cases h2 : x.val 2 = 1
    · refine Or.inl ?_
      simp [stereoSphere, h2]
    · refine Or.inr (by_contra fun h ↦ hx ⟨h2, h⟩)
  set ν : ℝ → ℝ := fun t ↦ 4 * Real.pi * (1 - Real.exp (2 * t / j)) with hν
  have hode : IsODESolution (fun x ↦ 4 * Real.pi * x - x ^ 2) ((j : ℝ) / 2) ν (Iio 0) := by
    intro t ht
    have hlt : Real.exp (2 * t / j) < 1 :=
      Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith [mem_Iio.1 ht]) hj)
    have h1 : 1 - Real.exp (2 * t / j) ≠ 0 := by linarith
    have hd := ((((hasDerivAt_id t).const_mul 2).div_const (j : ℝ)).exp.const_sub 1).const_mul
      (4 * Real.pi)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp only [hν, id_eq]
    have := Real.pi_ne_zero
    have := hj.ne'
    field_simp
    ring
  have hνV : ∀ t < 0, ν t ∈ massInterval (vol univ) := by
    intro t ht
    have hlt : Real.exp (2 * t / j) < 1 :=
      Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) hj)
    have h4 : 0 < 4 * Real.pi := by positivity
    refine ⟨mul_pos h4 (by linarith), ?_⟩
    rw [huniv, ENNReal.ofReal_lt_ofReal_iff h4]
    exact mul_lt_of_lt_one_right h4 (by linarith [Real.exp_pos (2 * t / j)])
  have hcr := IsSuperlevelAdmissible.singleCrossing isoperimetricInequality_sphere_roundMetric
    (half_pos hj) (isSuperlevelAdmissible_blochAmbient hf) hode hνV
  refine SingleCrossing.transfer (k := 4 * Real.pi) (by positivity) hcr
    (measurable_blochLog j f).aemeasurable fun t ↦ ?_
  have hA : MeasurableSet {y | t ≤ blochLog j f y} :=
    measurableSet_le measurable_const (measurable_blochLog j f)
  rw [← hU, ← hvol, Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂vol, x ∈ U from
    MeasureTheory.mem_ae_iff.2 hUc), ← hmap _ hA]
  refine measure_congr ?_
  filter_upwards [show ∀ᵐ x ∂vol, x ∈ U from MeasureTheory.mem_ae_iff.2 hUc] with x hx
  change t ≤ blochAmbient j f x ↔ t ≤ blochLog j f (stereoSphere x)
  rw [blochAmbient_eq_blochLog j f x (sub_ne_zero.2 (Ne.symm hx.1))]

/-- **Theorem 1.2 on the sphere**: the distribution function of `log (|f| / (1 + |z|²)^(j/2))`
crosses `1 - exp(2t/j)` at most once. -/
theorem singleCrossing_blochLog {j : ℕ} (hj : j ≠ 0) {f : Polynomial ℂ} (hf : f.natDegree ≤ j)
    (hf0 : f ≠ 0) :
    SingleCrossing sphericalMeasure (blochLog j f) (fun t ↦ 1 - Real.exp (2 * t / j)) 0 := by
  rcases lt_or_eq_of_le hf with hlt | heq
  · exact singleCrossing_blochLog_of_natDegree_lt hlt hf0
  -- Reduction: a root of `f` is moved to infinity.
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
  have hcr := singleCrossing_blochLog_of_natDegree_lt hgj hg0
  refine SingleCrossing.transfer (k := 1) one_pos (by simpa only [one_mul] using hcr)
    (measurable_blochLog j f).aemeasurable fun t ↦ ?_
  have hmp := measurePreserving_blochMoebius hunit
  rw [ENNReal.ofReal_one, one_mul, ← hmp.measure_preimage
    (measurableSet_le measurable_const (measurable_blochLog j f)).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [blochLog_blochShift_ae hunit hf hf0] with z hz
  change t ≤ blochLog j g z ↔
    t ≤ blochLog j f ((a * β * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ (a * β)))
  rw [hz]

end Monotonicity
