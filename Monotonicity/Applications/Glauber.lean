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
import AnalysisToolkit.Complex.LocalEstimates
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace

/-!
# Glauber coherent states

Theorems 4.2 and 5.3 of the paper, for the Bargmann-Fock spaces. The constant in the normalization
is `pα / (2π)`; the paper has `pα / π`, a misprint.

The function `u = log (|f| exp(-α|z|²/2))` satisfies `Δu = -2α` where `f ≠ 0`, so Theorem 1.2 and
the isoperimetric inequality of the plane give the crossing property of its distribution function
with that of the coherent states, `-2πt/α`. Theorems 4.2 and 5.3 then follow from the theorems for
`F(t) = K exp(p t)`; the equality cases use the rigidity in the sub-mean value property.

## Deviations from the paper

* Theorem 4.2 does not assume that `G` is continuous at the end points; the uniqueness needs the
  continuity at `1`.
* Theorem 5.3 does not exclude linear `G` when `Ω` has full measure: then there is equality for
  every `f`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Metric InnerProductSpace Laplacian Bundle
  TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {α p : ℝ} {G : ℝ → ℝ} {f : ℂ → ℂ}

/-- The function `u = log (|f(z)| exp(-α|z|²/2))`. -/
noncomputable def glauberLog (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f z‖ - α / 2 * ‖z‖ ^ 2

/-- The normalization (4.5), with the correct constant. -/
def IsGlauberNormalized (α p : ℝ) (f : ℂ → ℂ) : Prop :=
  p * α / (2 * Real.pi) * ∫ z, glauberDensity α p f z = 1

/-! ### Elementary facts -/

/-- The density is nonnegative. -/
private lemma glauberDensity_nonneg (α p : ℝ) (f : ℂ → ℂ) (z : ℂ) : 0 ≤ glauberDensity α p f z := by
  unfold glauberDensity; positivity

/-- The density of an entire function is continuous. -/
private lemma continuous_glauberDensity (hp : 0 < p) (hf : Differentiable ℂ f) :
    Continuous (glauberDensity α p f) := by
  have := hf.continuous
  exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le

/-- Where `f ≠ 0`, the density is `exp(p u)`. -/
private lemma glauberDensity_eq_exp {z : ℂ} (hz : f z ≠ 0) :
    glauberDensity α p f z = Real.exp (p * glauberLog α f z) := by
  have h0 : 0 < ‖f z‖ := norm_pos_iff.2 hz
  rw [glauberDensity, glauberLog, Real.rpow_def_of_pos (mul_pos h0 (Real.exp_pos _)),
    Real.log_mul h0.ne' (Real.exp_ne_zero _), Real.log_exp]
  congr 1
  ring

/-- The density vanishes at the zeros of `f`. -/
private lemma glauberDensity_eq_zero (hp : 0 < p) {z : ℂ} (hz : f z = 0) :
    glauberDensity α p f z = 0 := by
  simp [glauberDensity, hz, Real.zero_rpow hp.ne']

/-- A normalized function is not zero. -/
private lemma ne_zero_of_isGlauberNormalized (hp : 0 < p) (hnorm : IsGlauberNormalized α p f) :
    f ≠ 0 := by
  intro h
  have h0 : glauberDensity α p f = 0 := by
    funext z; exact glauberDensity_eq_zero hp (by simp [h])
  simp [IsGlauberNormalized, h0] at hnorm

/-- A nonzero entire function vanishes only on a null set. -/
private lemma ae_ne_zero (hf : Differentiable ℂ f) (hf0 : f ≠ 0) : ∀ᵐ z, f z ≠ 0 := by
  have han : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have hcod : f ⁻¹' {0}ᶜ ∈ codiscrete ℂ := by
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hf0
    exact han.preimage_zero_mem_codiscrete (x := z₀) hz₀
  have h := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  exact h hcod

/-- For a nonzero entire function, the density is `exp(p u)` almost everywhere. -/
private lemma glauberDensity_ae_eq_exp (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    ∀ᵐ z, glauberDensity α p f z = Real.exp (p * glauberLog α f z) :=
  (ae_ne_zero hf hf0).mono fun _ hz ↦ glauberDensity_eq_exp hz

/-- The function `u = log (|f| exp(-α|z|²/2))` is measurable. -/
private lemma measurable_glauberLog (hf : Differentiable ℂ f) :
    Measurable (glauberLog α f) := by
  have := hf.continuous.measurable
  unfold glauberLog
  fun_prop

/-- The density of a normalized function is integrable. -/
private lemma integrable_of_isGlauberNormalized (hnorm : IsGlauberNormalized α p f) :
    Integrable (glauberDensity α p f) := by
  by_contra h
  simp [IsGlauberNormalized, integral_undef h] at hnorm

/-! ### The coherent states -/

/-- The coherent states are entire functions. -/
theorem differentiable_glauberState (α : ℝ) (a : ℂ) : Differentiable ℂ (glauberState α a) := by
  unfold glauberState
  fun_prop

/-- The coherent states have no zeros. -/
private lemma glauberState_ne_zero (α : ℝ) (a z : ℂ) : glauberState α a z ≠ 0 :=
  Complex.exp_ne_zero _

/-- The weighted modulus of a coherent state is a Gaussian centred at `a`. -/
private lemma norm_glauberState_mul_exp (α : ℝ) (a z : ℂ) :
    ‖glauberState α a z‖ * Real.exp (-α * ‖z‖ ^ 2 / 2) = Real.exp (-α * ‖z - a‖ ^ 2 / 2) := by
  rw [glauberState, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The density of a coherent state is a Gaussian centred at `a`. -/
private lemma glauberDensity_glauberState (α p : ℝ) (a z : ℂ) :
    glauberDensity α p (glauberState α a) z = Real.exp (-(p * α / 2) * ‖z - a‖ ^ 2) := by
  rw [glauberDensity, norm_glauberState_mul_exp, ← Real.exp_mul]
  congr 1
  ring

/-- The function `u` of a coherent state is `-α|z - a|²/2`. -/
private lemma glauberLog_glauberState (α : ℝ) (a z : ℂ) :
    glauberLog α (glauberState α a) z = -(α / 2) * ‖z - a‖ ^ 2 := by
  have h := congrArg Real.log (norm_glauberState_mul_exp α a z)
  rw [Real.log_mul (norm_ne_zero_iff.2 (glauberState_ne_zero α a z)) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp] at h
  rw [glauberLog]
  linear_combination h

/-- The integral of the Gaussian `exp(-b|z - a|²)` over the plane is `π / b`. -/
private lemma integral_exp_neg_mul_norm_sub_sq {b : ℝ} (hb : 0 < b) (a : ℂ) :
    ∫ z : ℂ, Real.exp (-b * ‖z - a‖ ^ 2) = Real.pi / b := by
  rw [integral_sub_right_eq_self (fun z : ℂ ↦ Real.exp (-b * ‖z‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Complex.finrank_real_complex]
  norm_num

/-- The coherent states are normalized. -/
theorem isGlauberNormalized_glauberState (hα : 0 < α) (hp : 0 < p) (a : ℂ) :
    IsGlauberNormalized α p (glauberState α a) := by
  unfold IsGlauberNormalized
  simp_rw [glauberDensity_glauberState]
  rw [integral_exp_neg_mul_norm_sub_sq (by positivity)]
  field_simp

/-- For a coherent state, the set `{u ≥ t}` is a disc of area `-2πt/α`. -/
private lemma volume_setOf_le_glauberLog_state (hα : 0 < α) (a : ℂ) {t : ℝ} (ht : t ≤ 0) :
    volume {z | t ≤ glauberLog α (glauberState α a) z} =
      ENNReal.ofReal (-2 * Real.pi * t / α) := by
  have h0 : 0 ≤ -2 * t / α := div_nonneg (by linarith) hα.le
  have : {z | t ≤ glauberLog α (glauberState α a) z} = closedBall a (√(-2 * t / α)) := by
    ext z
    rw [mem_ofPred_eq, glauberLog_glauberState, mem_closedBall, dist_eq_norm,
      Real.le_sqrt (norm_nonneg _) h0, le_div_iff₀ hα]
    constructor <;> intro h <;> linarith
  rw [this, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt h0, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul h0]
  congr 1
  ring

/-! ### Decay and the crossing property -/

/-- The value of the density at `z` is bounded by its integral over the unit disc around `z`. -/
private lemma ofReal_pi_mul_glauberDensity_le (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (z : ℂ) :
    ENNReal.ofReal (Real.pi * glauberDensity α p f z) ≤
      ENNReal.ofReal (Real.exp (p * α / 2)) *
        ∫⁻ w in ball z 1, ENNReal.ofReal (glauberDensity α p f w) := by
  set g : ℂ → ℂ := fun w ↦ f w / glauberState α z w
  have hgd : Differentiable ℂ g :=
    hf.div (differentiable_glauberState α z) (glauberState_ne_zero α z)
  have hng (w : ℂ) : ‖g w‖ =
      ‖f w‖ * Real.exp (-α * ‖w‖ ^ 2 / 2) * Real.exp (α * ‖w - z‖ ^ 2 / 2) := by
    have h := norm_glauberState_mul_exp α z w
    have h0 := norm_ne_zero_iff.2 (glauberState_ne_zero α z w)
    rw [show α * ‖w - z‖ ^ 2 / 2 = -(-α * ‖w - z‖ ^ 2 / 2) by ring, Real.exp_neg, ← h, norm_div]
    field_simp
  have h1 := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball
    (a := z) (r := 1) one_pos hgd.differentiableOn hp.le
  have h2 : ‖g z‖ ^ p = glauberDensity α p f z := by
    simp [hng, glauberDensity]
  rw [one_pow, mul_one, h2] at h1
  refine h1.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hng, Real.mul_rpow (by positivity) (Real.exp_pos _).le, mul_comm, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (glauberDensity_nonneg α p f w)
  have hw1 : ‖w - z‖ ≤ 1 := by rw [← dist_eq_norm]; exact (mem_ball.1 hw).le
  have : ‖w - z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
  nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hp hα).le]

/-- The functions of the Bargmann-Fock space, with the weight, tend to `0` at infinity. -/
theorem tendsto_glauberDensity (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hint : Integrable (glauberDensity α p f)) :
    Tendsto (glauberDensity α p f) (cocompact ℂ) (𝓝 0) := by
  set d := glauberDensity α p f with hd
  have hd0 : ∀ w, 0 ≤ d w := glauberDensity_nonneg α p f
  have htail : Tendsto (fun z ↦ ∫ w, (ball z 1).indicator d w) (cocompact ℂ) (𝓝 0) := by
    rw [← integral_zero ℂ ℝ, ← Metric.cobounded_eq_cocompact]
    refine tendsto_integral_filter_of_dominated_convergence d
      (Eventually.of_forall fun z ↦ hint.1.indicator measurableSet_ball)
      (Eventually.of_forall fun z ↦ Eventually.of_forall fun w ↦ ?_) hint
      (Eventually.of_forall fun w ↦ ?_)
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun w _ ↦ hd0 w) w)]
      exact indicator_le_self' (fun w _ ↦ hd0 w) w
    · refine tendsto_const_nhds.congr' ?_
      rw [Metric.cobounded_eq_cocompact]
      filter_upwards [(isCompact_closedBall w 1).compl_mem_cocompact] with z hz
      rw [indicator_of_notMem]
      rw [mem_ball, dist_comm]
      exact fun h ↦ hz (mem_closedBall.2 h.le)
  refine squeeze_zero hd0 (g := fun z ↦
    Real.exp (p * α / 2) / Real.pi * ∫ w, (ball z 1).indicator d w) (fun z ↦ ?_)
    (by simpa using htail.const_mul (Real.exp (p * α / 2) / Real.pi))
  have h := ofReal_pi_mul_glauberDensity_le hα hp hf z
  rw [← hd, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall hd0), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun w ↦ hd0 w)), ← integral_indicator measurableSet_ball] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos, mul_comm]
  exact h

/-- The Laplacian of `|z|²` in the plane is `4`. -/
private lemma laplacian_norm_sq_complex (z : ℂ) : Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
  have h1 : fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) = fun x ↦ (2 • innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) x := by
    funext x
    rw [fderiv_norm_sq_apply]
    rfl
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z ![v, v] = 2 * ‖v‖ ^ 2 := by
    rw [iteratedFDeriv_two_apply, h1, ContinuousLinearMap.fderiv]
    rw [two_mul, ← real_inner_self_eq_norm_sq, two_smul]
    rfl
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h2, norm_one, Complex.norm_I]
  norm_num

/-- Where `f ≠ 0`, the function `u` is of class `C²` and `Δu = -2α`. -/
private lemma laplaceBeltrami_glauberLog (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) :
    ContDiffAt ℝ 2 (glauberLog α f) z ∧
      laplaceBeltrami 𝓘(ℝ, ℂ) (glauberLog α f) z = -(2 * α) := by
  have hharm := (hf.analyticAt z).harmonicAt_log_norm hz
  have hnorm : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hsq : ContDiffAt ℝ 2 ((α / 2) • fun w : ℂ ↦ ‖w‖ ^ 2) z := hnorm.const_smul (α / 2)
  have heq : glauberLog α f =
      (fun w ↦ Real.log ‖f w‖) - (α / 2) • fun w : ℂ ↦ ‖w‖ ^ 2 := rfl
  have hu : ContDiffAt ℝ 2 (glauberLog α f) z := heq ▸ hharm.1.sub hsq
  refine ⟨hu, ?_⟩
  have hgrad : DifferentiableAt ℝ (gradient (glauberLog α f)) z := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ (glauberLog α f)) z :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (toDual ℝ ℂ).symm.toContinuousLinearEquiv.differentiableAt.comp z h1
  rw [laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad, heq,
    hharm.1.laplacian_sub hsq, laplacian_smul _ hnorm, laplacian_norm_sq_complex,
    hharm.2.eq_of_nhds]
  simp only [Pi.zero_apply, smul_eq_mul]
  ring

/-- **Theorem 1.2 in the plane**: the distribution function of `log (|f| exp(-α|z|²/2))` crosses
`-2πt/α` at most once. -/
theorem singleCrossing_glauberLog (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) (hint : Integrable (glauberDensity α p f)) :
    SingleCrossing volume (glauberLog α f) (fun t ↦ -2 * Real.pi * t / α) 0 := by
  set U : Set ℂ := {z | f z ≠ 0}
  have hUo : IsOpen U := isOpen_ne.preimage hf.continuous
  have hadm : IsSuperlevelAdmissible 𝓘(ℝ, ℂ) (glauberLog α f) U ⊥ (2 * α) := by
    refine ⟨hUo, ?_, fun t _ ↦ ?_, fun z hz _ ↦ ?_⟩
    · exact contMDiffOn_iff_contDiffOn.2 fun z hz ↦
        (laplaceBeltrami_glauberLog hf hz).1.contDiffWithinAt
    · have hset : {x ∈ U | t ≤ glauberLog α f x} =
          {x | Real.exp (p * t) ≤ glauberDensity α p f x} := by
        ext x
        constructor
        · rintro ⟨hx, hxt⟩
          rw [mem_ofPred_eq, glauberDensity_eq_exp hx]
          gcongr
        · intro hx
          have hfx : f x ≠ 0 := fun h ↦ by
            rw [mem_ofPred_eq, glauberDensity_eq_zero hp h] at hx
            exact (Real.exp_pos _).not_ge hx
          rw [mem_ofPred_eq, glauberDensity_eq_exp hfx, Real.exp_le_exp] at hx
          exact ⟨hfx, le_of_mul_le_mul_left hx hp⟩
      rw [hset]
      obtain ⟨K, hK, hKs⟩ := mem_cocompact.1
        ((tendsto_glauberDensity hα hp hf hint).eventually_lt_const (Real.exp_pos (p * t)))
      refine hK.of_isClosed_subset (isClosed_le continuous_const
        (continuous_glauberDensity hp hf)) fun x hx ↦ ?_
      by_contra h
      exact (hKs h).not_ge hx
    · exact (laplacian_eq_laplaceBeltrami _ _).trans (laplaceBeltrami_glauberLog hf hz).2 |>.ge
  have hode : IsODESolution (fun x ↦ 4 * Real.pi * x) (2 * α) (fun t ↦ -2 * Real.pi * t / α)
      (Iio 0) := by
    intro t (ht : t < 0)
    have h := (((hasDerivAt_id t).const_mul (-2 * Real.pi)).div_const α).hasDerivWithinAt
      (s := Iio (0 : ℝ))
    refine h.congr_deriv ?_
    have := ht.ne
    have := Real.pi_ne_zero
    field_simp
    ring
  have hcr := hadm.singleCrossing isoperimetricInequality_complex (by positivity) hode
    fun t ht ↦ ⟨div_pos (by nlinarith [Real.pi_pos]) hα, by
      rw [volumeMeasure_eq_riemannianVolume, riemannianVolume_eq_volume,
        measure_univ_of_isAddLeftInvariant (volume : Measure ℂ)]
      exact ENNReal.ofReal_lt_top⟩
  rwa [volumeMeasure_eq_riemannianVolume, riemannianVolume_eq_volume,
    Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ z, z ∈ U from ae_ne_zero hf hf0)] at hcr

/-! ### The normalized functions -/

/-- `F(t) = (pα/2π) exp(p t)` and `ν(t) = -2πt/α` satisfy the assumptions of Theorem 1.3. -/
private lemma isNormalizedProfile_glauber (hα : 0 < α) (hp : 0 < p) :
    IsNormalizedProfile (fun t ↦ p * α / (2 * Real.pi) * Real.exp (p * t))
      (fun t ↦ -2 * Real.pi * t / α) 0 := by
  have : 0 < p * α / (2 * Real.pi) := by positivity
  refine ⟨by fun_prop, fun a b h ↦ ?_, ?_, by fun_prop, fun t ht ↦ ?_, ?_, ?_⟩
  · gcongr
  · have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)).const_mul
      (p * α / (2 * Real.pi))
    simpa using this
  · exact div_pos (by nlinarith [Real.pi_pos]) hα
  · have h : Continuous fun t : ℝ ↦ -2 * Real.pi * t / α := by fun_prop
    exact (h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · have hd (t : ℝ) : deriv (fun t ↦ p * α / (2 * Real.pi) * Real.exp (p * t)) t *
        (-2 * Real.pi * t / α) = p ^ 2 * (-t * Real.exp (-(p * -t))) := by
      have h := (((hasDerivAt_id t).const_mul p).exp.const_mul (p * α / (2 * Real.pi)))
      simp only [id_eq, mul_one] at h
      rw [h.deriv, show -(p * -t) = p * t by ring]
      have := Real.pi_ne_zero
      field_simp
    have hgamma : ∫ x in Ioi (0 : ℝ), x * Real.exp (-(p * x)) = (1 / p) ^ 2 := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hp
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
        Real.Gamma_two, mul_one] using h
    simp_rw [hd]
    rw [integral_const_mul, ← integral_Iic_eq_integral_Iio,
      integral_comp_neg_Iic 0 (fun x ↦ x * Real.exp (-(p * x))), neg_zero, hgamma]
    field_simp

/-- The normalization of `f` in the form `∫ F(u) = 1`. -/
private lemma lintegral_exp_glauberLog (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hnorm : IsGlauberNormalized α p f) :
    ∫⁻ z, ENNReal.ofReal (p * α / (2 * Real.pi) * Real.exp (p * glauberLog α f z)) = 1 := by
  have hK : 0 < p * α / (2 * Real.pi) := by positivity
  have hint := integrable_of_isGlauberNormalized hnorm
  have hae := glauberDensity_ae_eq_exp (α := α) (p := p) hf
    (ne_zero_of_isGlauberNormalized hp hnorm)
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_const_mul,
    ← integral_congr_ae hae, hnorm, ENNReal.ofReal_one]
  · exact (hint.congr hae).const_mul _
  · exact Eventually.of_forall fun z ↦ mul_nonneg hK.le (Real.exp_pos _).le

/-- The crossing property for normalized functions. -/
private lemma singleCrossing_of_isGlauberNormalized (hα : 0 < α) (hp : 0 < p)
    (hf : Differentiable ℂ f) (hnorm : IsGlauberNormalized α p f) :
    SingleCrossing volume (glauberLog α f) (fun t ↦ -2 * Real.pi * t / α) 0 :=
  singleCrossing_glauberLog hα hp hf (ne_zero_of_isGlauberNormalized hp hnorm)
    (integrable_of_isGlauberNormalized hnorm)

/-- The pointwise bound for normalized functions. -/
theorem glauberDensity_le_one (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hnorm : IsGlauberNormalized α p f) (z : ℂ) : glauberDensity α p f z ≤ 1 := by
  have h1 := (singleCrossing_of_isGlauberNormalized hα hp hf hnorm).ae_exp_le_one
    (K := p * α / (2 * Real.pi)) hp (isNormalizedProfile_glauber hα hp)
    (lintegral_exp_glauberLog hα hp hf hnorm)
  have h2 : ∀ᵐ z, glauberDensity α p f z ≤ 1 := by
    filter_upwards [h1, glauberDensity_ae_eq_exp (α := α) (p := p) hf
      (ne_zero_of_isGlauberNormalized hp hnorm)] with w hw he
    rwa [he]
  have hc := continuous_glauberDensity (α := α) hp hf
  have h3 : (fun w ↦ max (glauberDensity α p f w) 1) = fun _ ↦ 1 :=
    (Continuous.ae_eq_iff_eq volume (hc.max continuous_const) continuous_const).1
      (h2.mono fun w hw ↦ max_eq_right hw)
  exact max_eq_right_iff.1 (congrFun h3 z)

/-- The normalized functions with the distribution function of the coherent states are coherent
states, up to a unimodular factor. -/
theorem exists_eq_glauberState (hα : 0 < α) (hp : 0 < p) (hf : Differentiable ℂ f)
    (hnorm : IsGlauberNormalized α p f)
    (h : ∀ t < 0, volume.real {z | t ≤ glauberLog α f z} = -2 * Real.pi * t / α) :
    ∃ a w : ℂ, ‖w‖ = 1 ∧ ∀ z, f z = w * glauberState α a z := by
  have hK : 0 < p * α / (2 * Real.pi) := by positivity
  set d := glauberDensity α p f with hd
  have hdc : Continuous d := continuous_glauberDensity hp hf
  have hint : Integrable d := integrable_of_isGlauberNormalized hnorm
  have hf0 := ne_zero_of_isGlauberNormalized hp hnorm
  -- the density takes the values close to `1`
  have hex (t : ℝ) (ht : t < 0) : ∃ z, Real.exp (p * t) ≤ d z := by
    have hpos : 0 < volume.real {z | t ≤ glauberLog α f z} := by
      rw [h t ht]
      exact div_pos (by nlinarith [Real.pi_pos]) hα
    have hne : volume {z | t ≤ glauberLog α f z} ≠ 0 := fun h0 ↦ by
      simp [Measure.real, h0] at hpos
    obtain ⟨z, hz, hfz⟩ : ∃ z, t ≤ glauberLog α f z ∧ f z ≠ 0 := by
      by_contra hcon
      exact hne <| measure_mono_null (fun z hz ↦ by
        simp only [mem_ofPred_eq, not_not]
        exact not_not.1 fun hfz ↦ hcon ⟨z, hz, hfz⟩) (ae_iff.1 (ae_ne_zero hf hf0))
    refine ⟨z, ?_⟩
    rw [hd, glauberDensity_eq_exp hfz]
    gcongr
  -- the maximum is attained, and it is `1`
  obtain ⟨z₁, hz₁⟩ := hex (-1) (by norm_num)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ∀ z, d z ≤ d z₀ := by
    refine hdc.exists_forall_ge' z₁ ?_
    exact ((tendsto_glauberDensity hα hp hf hint).eventually_lt_const
      (lt_of_lt_of_le (Real.exp_pos _) hz₁)).mono fun _ h ↦ h.le
  have h1 : d z₀ = 1 := by
    refine le_antisymm (glauberDensity_le_one hα hp hf hnorm z₀) ?_
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (p * t)) (𝓝[<] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ ↦ Real.exp (p * t) := by fun_prop
      exact (hc.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    obtain ⟨z, hz⟩ := hex t ht
    exact hz.trans (hz₀ z)
  -- translate the maximum to the origin
  set F : ℂ → ℂ := fun z ↦ glauberState α (-z₀) z * f (z + z₀) with hF
  have hFd : Differentiable ℂ F :=
    (differentiable_glauberState α (-z₀)).mul (hf.comp (differentiable_id.add_const z₀))
  have hdF (z : ℂ) : glauberDensity α p F z = d (z + z₀) := by
    rw [hd, glauberDensity, glauberDensity, hF, norm_mul, mul_right_comm,
      norm_glauberState_mul_exp, sub_neg_eq_add, mul_comm]
  have hF0 : ‖F 0‖ ^ p = 1 := by
    have h := hdF 0
    rw [zero_add, h1] at h
    simpa [glauberDensity] using h
  set ρ : ℝ → ℝ := fun r ↦ p * α / (2 * Real.pi) * Real.exp (-(p * α / 2) * r ^ 2) with hρ
  have hρm : Measurable ρ := by rw [hρ]; fun_prop
  have huniv : {z : ℂ | ‖z‖ₑ < ⊤} = univ := by ext; simp
  have hρ1 : ∫⁻ z in {z : ℂ | ‖z‖ₑ < ⊤}, ENNReal.ofReal (ρ ‖z‖) = 1 := by
    have hb : 0 < p * α / 2 := by positivity
    have hg := integral_exp_neg_mul_norm_sub_sq hb 0
    simp only [sub_zero] at hg
    have hgi : Integrable fun z : ℂ ↦ Real.exp (-(p * α / 2) * ‖z‖ ^ 2) := by
      by_contra hi
      rw [integral_undef hi] at hg
      exact (div_pos Real.pi_pos hb).ne hg
    rw [huniv, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (hgi.const_mul _) (Eventually.of_forall fun z ↦ by positivity)]
    rw [integral_const_mul, hg, ← ENNReal.ofReal_one]
    congr 1
    field_simp
  have hFρ (z : ℂ) : ‖F z‖ ^ p * ρ ‖z‖ = p * α / (2 * Real.pi) * d (z + z₀) := by
    rw [← hdF, glauberDensity, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le,
      ← Real.exp_mul, hρ]
    rw [show -α * ‖z‖ ^ 2 / 2 * p = -(p * α / 2) * ‖z‖ ^ 2 by ring]
    ring
  have hle : ∫⁻ z in {z : ℂ | ‖z‖ₑ < ⊤}, ENNReal.ofReal (‖F z‖ ^ p * ρ ‖z‖) ≤
      ENNReal.ofReal (‖F 0‖ ^ p) := by
    rw [huniv, Measure.restrict_univ, hF0]
    simp_rw [hFρ]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint.comp_add_right z₀).const_mul _)
        (Eventually.of_forall fun z ↦ mul_nonneg hK.le (glauberDensity_nonneg α p f _)),
      integral_const_mul, integral_add_right_eq_self d z₀, hnorm]
  have hconst := eq_const_of_lintegral_le (R := ⊤) hp hFd.differentiableOn hρm
    (fun r _ _ ↦ by positivity) hρ1 hle
  refine ⟨z₀, F 0, (Real.rpow_left_inj (norm_nonneg _) zero_le_one hp.ne').1 (by
    rw [hF0, Real.one_rpow]), fun z ↦ ?_⟩
  have h := hconst (z - z₀) (by simp)
  have hinv : glauberState α (-z₀) (z - z₀) * glauberState α z₀ z = 1 := by
    rw [glauberState, glauberState, ← Complex.exp_add, ← Complex.exp_zero, norm_neg, map_neg]
    congr 1
    have h2 : (‖z₀‖ : ℂ) ^ 2 = starRingEnd ℂ z₀ * z₀ := (Complex.conj_mul' z₀).symm
    linear_combination (-(α : ℂ)) * h2
  simp only [hF] at h ⊢
  rw [sub_add_cancel] at h
  rw [← h, mul_right_comm, hinv, one_mul]

/-! ### Convex functions without continuity at the end points -/

/-- A convex function on `[0, 1]` has a limit at `0` from the right, which is at most its value at
`0`. -/
private lemma exists_tendsto_nhdsGT_of_convexOn {G : ℝ → ℝ} (hG : ConvexOn ℝ (Icc 0 1) G) :
    ∃ L, Tendsto G (𝓝[>] 0) (𝓝 L) ∧ L ≤ G 0 := by
  set k := (G (3 / 4) - G (1 / 2)) / (3 / 4 - 1 / 2) with hk
  have hle (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : G x ≤ (1 - x) * G 0 + x * G 1 := by
    have h := hG.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 hx.2) hx.1 (by ring)
    simpa using h
  have hmem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have hanti : AntitoneOn (fun x ↦ G x - k * x) (Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    have h1 := hG.slope_mono_adjacent (hmem hx) (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      hxy hy.2
    have h2 := hG.slope_mono_adjacent (hmem hy) (show (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      hy.2 (by norm_num)
    have h3 := (div_le_iff₀ (sub_pos.2 hxy)).1 (h1.trans h2)
    rw [← hk] at h3
    dsimp only
    linarith
  have hbdd : BddAbove ((fun x ↦ G x - k * x) '' Ioo 0 (1 / 2)) := by
    refine ⟨|G 0| + |G 1| + |k|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx1 := (hmem hx).2
    have h1 : (1 - x) * G 0 ≤ |G 0| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.2 hx1)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hx.1]))
    have h2 : x * G 1 ≤ |G 1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hx.1.le).trans
        (mul_le_of_le_one_left (abs_nonneg _) hx1)
    have h3 : -(k * x) ≤ |k| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_pos hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hx1
    dsimp only
    linarith [hle x (hmem hx)]
  have hlim := hanti.tendsto_nhdsWithin_Ioo_right (by norm_num) hbdd
  have hlin : Tendsto (fun x : ℝ ↦ k * x) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun x : ℝ ↦ k * x := by fun_prop
    exact (h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hG' := (hlim.add hlin).congr (f₂ := G) fun x ↦ sub_add_cancel _ _
  refine ⟨_, hG', ?_⟩
  have hr : Tendsto (fun x : ℝ ↦ (1 - x) * G 0 + x * G 1) (𝓝[>] 0) (𝓝 (G 0)) := by
    have h : Continuous fun x : ℝ ↦ (1 - x) * G 0 + x * G 1 := by fun_prop
    exact (h.tendsto' 0 (G 0) (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hG' hr ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
  exact hle x (Ioo_subset_Icc_self hx)

/-- A convex function on `[0, 1]` agrees in the interior with a continuous convex function, whose
values at the end points are not larger. -/
private lemma exists_continuous_convexOn {G : ℝ → ℝ} (hG : ConvexOn ℝ (Icc 0 1) G) :
    ∃ H : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) H ∧ ContinuousOn H (Icc 0 1) ∧ EqOn H G (Ioo 0 1) ∧
      H 0 ≤ G 0 ∧ H 1 ≤ G 1 := by
  obtain ⟨L₀, hL₀, h0⟩ := exists_tendsto_nhdsGT_of_convexOn hG
  have hrefl : ConvexOn ℝ (Icc 0 1) fun x ↦ G (1 - x) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hm {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 1 - z ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 hz.2, sub_le_self _ hz.1⟩
    have h := hG.2 (hm hx) (hm hy) ha hb hab
    have he : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      linear_combination -hab
    dsimp only
    rwa [he]
  obtain ⟨L₁, hL₁, h1⟩ := exists_tendsto_nhdsGT_of_convexOn hrefl
  rw [sub_zero] at h1
  have hL₁' : Tendsto G (𝓝[<] 1) (𝓝 L₁) := by
    have h : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦
        sub_pos.2 (mem_Iio.1 hx)⟩
      have hc : Continuous fun x : ℝ ↦ 1 - x := by fun_prop
      exact (hc.tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact (hL₁.comp h).congr fun x ↦ by simp
  set H : ℝ → ℝ := fun x ↦ if x = 0 then L₀ else if x = 1 then L₁ else G x with hH
  have hHG : EqOn H G (Ioo 0 1) := fun x hx ↦ by simp [hH, hx.1.ne', hx.2.ne]
  have hH0 : H 0 = L₀ := by simp [hH]
  have hH1 : H 1 = L₁ := by simp [hH]
  have hcont : ContinuousOn H (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · refine ((continuousWithinAt_Ioi_iff_Ici (f := H) (a := (0 : ℝ))).1 ?_).mono
        Icc_subset_Ici_self
      rw [ContinuousWithinAt, hH0]
      exact hL₀.congr' (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun y hy ↦ (hHG hy).symm)
    rcases hx.2.eq_or_lt with rfl | hx1
    · refine ((continuousWithinAt_Iio_iff_Iic (f := H) (a := (1 : ℝ))).1 ?_).mono
        Icc_subset_Iic_self
      rw [ContinuousWithinAt, hH1]
      exact hL₁'.congr' (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun y hy ↦ (hHG hy).symm)
    have hGx : ContinuousAt G x := by
      refine hG.continuousOn_interior.continuousAt ?_
      rw [interior_Icc]
      exact isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩
    exact (hGx.congr (mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩)
      fun y hy ↦ (hHG hy).symm)).continuousWithinAt
  refine ⟨H, ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩, hcont, hHG, hH0 ▸ h0,
    hH1 ▸ h1⟩
  -- approximate the two points by interior points
  set φ : ℝ → ℝ → ℝ := fun z ε ↦ (1 - ε) * z + ε * (1 / 2) with hφ
  have hφI {z ε : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      φ z ε ∈ Ioo (0 : ℝ) 1 := by
    have h2 : 0 ≤ (1 - ε) * z := mul_nonneg (sub_nonneg.2 hε.2.le) hz.1
    have h3 : (1 - ε) * z ≤ 1 - ε := mul_le_of_le_one_right (sub_nonneg.2 hε.2.le) hz.2
    exact ⟨by simp only [hφ]; linarith [hε.1], by simp only [hφ]; linarith [hε.1]⟩
  have hlim {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun ε ↦ H (φ z ε)) (𝓝[>] 0) (𝓝 (H z)) := by
    refine (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous (φ z) := by simp only [hφ]; fun_prop
      exact (hc.tendsto' 0 z (by simp [hφ])).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      exact Ioo_subset_Icc_self (hφI hz hε)
  have hcomb : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  refine le_of_tendsto_of_tendsto (hlim hcomb) (((hlim hx).const_smul a).add
    ((hlim hy).const_smul b)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  have he : φ (a • x + b • y) ε = a • φ x ε + b • φ y ε := by
    simp only [hφ, smul_eq_mul]
    linear_combination (-(ε * (1 / 2))) * hab
  rw [hHG (hφI hcomb hε), hHG (hφI hx hε), hHG (hφI hy hε), he]
  exact hG.2 (Ioo_subset_Icc_self (hφI hx hε)) (Ioo_subset_Icc_self (hφI hy hε)) ha hb hab

/-- If the continuous representative `H` of `G` is negative at `0`, the functional is `-∞` for every
normalized `f`. -/
private lemma extIntegral_eq_bot (hα : 0 < α) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hG0 : G 0 = 0) {H : ℝ → ℝ} (hHc : ContinuousOn H (Icc 0 1)) (hHG : EqOn H G (Ioo 0 1))
    (hH0 : H 0 < 0) (hf : Differentiable ℂ f) (hnorm : IsGlauberNormalized α p f) :
    extIntegral volume (fun z ↦ G (glauberDensity α p f z)) = ⊥ := by
  set d := glauberDensity α p f with hd
  have hd0 : ∀ z, 0 ≤ d z := glauberDensity_nonneg α p f
  have hd1 : ∀ z, d z ≤ 1 := glauberDensity_le_one hα hp hf hnorm
  have hint : Integrable d := integrable_of_isGlauberNormalized hnorm
  have hf0 := ne_zero_of_isGlauberNormalized hp hnorm
  -- the positive part is integrable
  have : ∫⁻ z, ENNReal.ofReal (G (d z)) ≠ ⊤ := by
    have hle (z : ℂ) : G (d z) ≤ |G 1| * d z := by
      have h := hG.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (sub_nonneg.2 (hd1 z)) (hd0 z) (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hG0] at h
      rw [mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (hd0 z))
    exact ne_top_of_le_ne_top (hint.const_mul |G 1|).lintegral_lt_top.ne
      (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hle z))
  -- the negative part is not
  have hneg : ∫⁻ z, ENNReal.ofReal (-G (d z)) = ⊤ := by
    have h0 := (hHc 0 (left_mem_Icc.2 zero_le_one)).eventually_lt_const
      (show H 0 < H 0 / 2 by linarith)
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 h0
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1
      ((tendsto_glauberDensity hα hp hf hint).eventually_lt_const
        (lt_min hδ zero_lt_one))
    have hae : ∀ᵐ z, Kᶜ.indicator (fun _ ↦ ENNReal.ofReal (-(H 0 / 2))) z ≤
        ENNReal.ofReal (-G (d z)) := by
      filter_upwards [ae_ne_zero hf hf0] with z hz
      refine indicator_apply_le' (fun hz' ↦ ?_) (fun _ ↦ zero_le)
      have hzd : d z < min δ 1 := hKs hz'
      have hdpos : 0 < d z := by
        rw [hd, glauberDensity_eq_exp hz]; exact Real.exp_pos _
      have hI : d z ∈ Ioo (0 : ℝ) 1 := ⟨hdpos, hzd.trans_le (min_le_right _ _)⟩
      have h : H (d z) < H 0 / 2 := hδs ⟨by
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hdpos]
        exact hzd.trans_le (min_le_left _ _), Ioo_subset_Icc_self hI⟩
      rw [hHG hI] at h
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have htop : volume Kᶜ = ⊤ := by
      rw [measure_compl hK.measurableSet hK.measure_lt_top.ne,
        measure_univ_of_isAddLeftInvariant (volume : Measure ℂ),
        ENNReal.top_sub hK.measure_lt_top.ne]
    have h := lintegral_mono_ae hae
    rw [lintegral_indicator_const hK.measurableSet.compl, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne'] at h
    exact top_le_iff.1 h
  rw [extIntegral, hneg, EReal.coe_ennreal_top, EReal.sub_top]

/-- If `H(0) = 0`, the functional does not change when `G(|f|ᵖ e^(-pα|z|²/2))` is replaced by
`H(exp(p u))`. -/
private lemma extIntegral_eq_of_eqOn (hα : 0 < α) (hp : 0 < p) (hG0 : G 0 = 0) {H : ℝ → ℝ}
    (hHG : EqOn H G (Ioo 0 1)) (hH0 : H 0 = 0) (hf : Differentiable ℂ f)
    (hnorm : IsGlauberNormalized α p f) :
    extIntegral volume (fun z ↦ G (glauberDensity α p f z)) =
      extIntegral volume (fun z ↦ H (Real.exp (p * glauberLog α f z))) := by
  have hf0 := ne_zero_of_isGlauberNormalized hp hnorm
  have hnull := (singleCrossing_of_isGlauberNormalized hα hp hf hnorm).measure_eq_zero
    (isNormalizedProfile_glauber hα hp) (lintegral_exp_glauberLog hα hp hf hnorm)
  refine extIntegral_congr_ae ?_
  filter_upwards [ae_ne_zero hf hf0, measure_eq_zero_iff_ae_notMem.1 hnull] with z hz hu
  have he := glauberDensity_eq_exp (α := α) (p := p) hz
  rw [← he]
  have h1 : glauberDensity α p f z < 1 := by
    rw [he, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hp (not_le.1 hu)
  rcases (glauberDensity_nonneg α p f z).eq_or_lt with h0 | h0
  · rw [← h0, hH0, hG0]
  · exact (hHG ⟨h0, h1⟩).symm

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
  obtain ⟨H, hH, hHc, hHG, hH0, hH1⟩ := exists_continuous_convexOn hG
  have hK : 0 < p * α / (2 * Real.pi) := by positivity
  have hstate (a : ℂ) := isGlauberNormalized_glauberState hα hp a
  have hsd (a : ℂ) := differentiable_glauberState α a
  have h₀ (a : ℂ) (t : ℝ) (ht : t < 0) := volume_setOf_le_glauberLog_state hα a ht.le
  have hu₀ (a : ℂ) := (measurable_glauberLog (α := α) (hsd a)).aemeasurable (μ := volume)
  have hcr := singleCrossing_of_isGlauberNormalized hα hp hf hnorm
  have hF := isNormalizedProfile_glauber hα hp
  have hn := lintegral_exp_glauberLog hα hp hf hnorm
  rw [hG0] at hH0
  refine ⟨fun a ↦ ?_, fun hGc1 hlin a heq hbot ↦ ?_⟩
  · rcases hH0.eq_or_lt with h | h
    · rw [extIntegral_eq_of_eqOn hα hp hG0 hHG h hf hnorm,
        extIntegral_eq_of_eqOn hα hp hG0 hHG h (hsd a) (hstate a)]
      exact hcr.extIntegral_exp_le hK hF hn (hu₀ a) (h₀ a) hH hHc h
    · rw [extIntegral_eq_bot hα hp hG hG0 hHc hHG h hf hnorm]
      exact bot_le
  have h : H 0 = 0 := hH0.eq_or_lt.resolve_right fun h ↦
    hbot (extIntegral_eq_bot hα hp hG hG0 hHc hHG h hf hnorm)
  have h1 : H 1 = G 1 := by
    have hlimH : Tendsto H (𝓝[<] 1) (𝓝 (H 1)) :=
      (hHc 1 (right_mem_Icc.2 zero_le_one)).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    have hlimG : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) :=
      hGc1.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    exact tendsto_nhds_unique hlimH (hlimG.congr'
      (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ (hHG hx).symm))
  have hEq : EqOn G H (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [h, hG0]
    rcases hx.2.eq_or_lt with rfl | hx1
    · exact h1.symm
    exact (hHG ⟨hx0, hx1⟩).symm
  have hHlin : ¬ IsLinearOn H 1 := fun ⟨c, hc⟩ ↦ hlin ⟨c, fun x hx ↦ (hEq hx).trans (hc x hx)⟩
  rw [extIntegral_eq_of_eqOn hα hp hG0 hHG h hf hnorm] at heq hbot
  rw [extIntegral_eq_of_eqOn hα hp hG0 hHG h (hsd a) (hstate a)] at heq
  exact exists_eq_glauberState hα hp hf hnorm
    (hcr.eq_of_extIntegral_exp_eq hK hF hn (hu₀ a) (h₀ a) hH hHc h hHlin heq hbot)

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
  have hK : 0 < p * α / (2 * Real.pi) := by positivity
  set q : ℝ → ℝ := fun s ↦ Real.exp (-p * α * s / (2 * Real.pi)) with hq
  have hqν (t : ℝ) : q (-2 * Real.pi * t / α) = Real.exp (p * t) := by
    have := Real.pi_ne_zero
    have := hα.ne'
    simp only [hq]
    congr 1
    field_simp
  have huniv : volume (univ : Set ℂ) = ⊤ := measure_univ_of_isAddLeftInvariant volume
  have hanti : StrictAntiOn (fun t ↦ -2 * Real.pi * t / α) (Iio 0) := fun x _ y _ hxy ↦
    div_lt_div_of_pos_right (mul_lt_mul_of_neg_left hxy (by linarith [Real.pi_pos])) hα
  have hbij : BijOn (fun t ↦ -2 * Real.pi * t / α) (Iio 0)
      (massInterval (volume (univ : Set ℂ))) := by
    refine ⟨fun t (ht : t < 0) ↦ ?_, hanti.injOn, fun x hx ↦ ?_⟩
    · rw [huniv]
      exact ⟨div_pos (by nlinarith [Real.pi_pos]) hα, ENNReal.ofReal_lt_top⟩
    · refine ⟨-(α * x) / (2 * Real.pi), div_neg_of_neg_of_pos
        (neg_lt_zero.2 (mul_pos hα hx.1)) Real.two_pi_pos, ?_⟩
      have := Real.pi_ne_zero
      have := hα.ne'
      field_simp
  have h := (singleCrossing_of_isGlauberNormalized hα hp hf hnorm).setLIntegral_exp_le hK
    (isNormalizedProfile_glauber hα hp) hanti hbij (q := q) (fun t _ ↦ hqν t)
    (lintegral_exp_glauberLog hα hp hf hnorm) hG hGc hG0 hGpos hΩ
  have hae := glauberDensity_ae_eq_exp (α := α) (p := p) hf
    (ne_zero_of_isGlauberNormalized hp hnorm)
  have hint : ∫⁻ z in Ω, ENNReal.ofReal (G (Real.exp (p * glauberLog α f z))) =
      ∫⁻ z in Ω, ENNReal.ofReal (G (glauberDensity α p f z)) :=
    lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun z hz ↦ by simp only [hz]))
  have hset (c : ℝ) : {z | c ≤ Real.exp (p * glauberLog α f z)} =ᵐ[volume]
      {z | c ≤ glauberDensity α p f z} :=
    eventuallyEqSet_iff.2 (hae.mono fun z hz ↦ by simp only [mem_ofPred_eq, hz])
  -- the distribution function is that of the coherent states only for coherent states
  have hstate : (∀ t < 0, volume.real {z | t ≤ glauberLog α f z} = -2 * Real.pi * t / α) ↔
      ∃ a w : ℂ, ‖w‖ = 1 ∧ ∀ z, f z = w * glauberState α a z := by
    refine ⟨exists_eq_glauberState hα hp hf hnorm, fun ⟨a, w, hw, hfw⟩ t ht ↦ ?_⟩
    have hlog : glauberLog α f = glauberLog α (glauberState α a) := by
      funext z
      rw [glauberLog, glauberLog, hfw, norm_mul, hw, one_mul]
    rw [hlog, Measure.real, volume_setOf_le_glauberLog_state hα a ht.le,
      ENNReal.toReal_ofReal]
    exact div_nonneg (by nlinarith [Real.pi_pos]) hα.le
  rw [hint, huniv, hstate] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun hV0 hVt ↦ ?_, h3, h4⟩
  rw [h2 hV0 hVt.lt_top]
  refine and_congr_right fun ⟨a, w, hw, hfw⟩ ↦
    ⟨fun hΩq ↦ ⟨_, hΩq.trans (hset _)⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  suffices q (volume Ω).toReal = c by
    rw [this]
    exact hc.trans (hset c).symm
  have hd (z : ℂ) : glauberDensity α p f z =
      Real.exp (p * glauberLog α (glauberState α a) z) := by
    have he : glauberDensity α p f z = glauberDensity α p (glauberState α a) z := by
      rw [glauberDensity, glauberDensity, hfw, norm_mul, hw, one_mul]
    rw [he, glauberDensity_eq_exp (glauberState_ne_zero α a z)]
  have hVc : volume Ω = volume {z | c ≤ glauberDensity α p f z} := measure_congr hc
  have hc0 : 0 < c := by
    by_contra hc0
    refine hVt (hVc.trans (?_ : _ = ⊤))
    rw [← huniv]
    congr 1
    exact eq_univ_of_forall fun z ↦ (not_lt.1 hc0).trans (glauberDensity_nonneg α p f z)
  have hc1 : c ≤ 1 := by
    by_contra hc1
    refine hV0 (hVc.trans ?_)
    refine measure_mono_null (fun z hz ↦ ?_) measure_empty
    exact hc1 (le_trans hz (glauberDensity_le_one hα hp hf hnorm z))
  set t := Real.log c / p with ht
  have hct : c = Real.exp (p * t) := by
    rw [ht, mul_div_cancel₀ _ hp.ne', Real.exp_log hc0]
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hc0.le hc1) hp.le
  have hsets : {z | c ≤ glauberDensity α p f z} =
      {z | t ≤ glauberLog α (glauberState α a) z} := by
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, hd, hct, Real.exp_le_exp, mul_le_mul_iff_right₀ hp]
  rw [hVc, hsets, volume_setOf_le_glauberLog_state hα a ht0,
    ENNReal.toReal_ofReal (div_nonneg (by nlinarith [Real.pi_pos]) hα.le), hqν, ← hct]

end Monotonicity
