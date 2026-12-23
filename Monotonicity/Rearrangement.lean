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

omit [MeasurableSpace X] in
private lemma superlevel_subset {s t : ℝ} (h : s ≤ t) : {x | t ≤ u x} ⊆ {x | s ≤ u x} :=
  ofPred_subset_ofPred.2 fun _ hx ↦ h.trans hx

/-! ### The kernel `k = g(F) F'`, where `g` is the right derivative of `G` -/

/-- The product `g(F(t)) F'(t)`, for the right derivative `g` of `G`. -/
private noncomputable def kernel (F G : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (deriv F t) * ENNReal.ofReal (derivWithin G (Ioi (F t)) (F t))

private lemma measurable_kernel (hF : IsNormalizedProfile F ν t₀) : Measurable (kernel F G) :=
  (measurable_deriv F).ennreal_ofReal.mul
    ((measurable_derivWithin_Ioi G).comp hF.contDiff.continuous.measurable).ennreal_ofReal

private lemma profile_pos (hF : IsNormalizedProfile F ν t₀) (t : ℝ) : 0 < F t := by
  have h1 : 0 ≤ F (t - 1) := le_of_tendsto hF.tendsto_atBot
    ((eventually_le_atBot (t - 1)).mono fun s hs ↦ hF.strictMono.monotone hs)
  exact h1.trans_lt (hF.strictMono (by linarith))

private lemma profile_hasDerivAt (hF : IsNormalizedProfile F ν t₀) (t : ℝ) :
    HasDerivAt F (deriv F t) t :=
  (hF.contDiff.differentiable one_ne_zero t).hasDerivAt

private lemma profile_image_Iic (hF : IsNormalizedProfile F ν t₀) (y : ℝ) :
    F '' Iic y = Ioc 0 (F y) := by
  apply Subset.antisymm
  · rintro x ⟨t, ht, rfl⟩
    exact ⟨profile_pos hF t, hF.strictMono.monotone ht⟩
  · rintro x ⟨hx0, hx⟩
    rcases hx.eq_or_lt with rfl | hlt
    · exact mem_image_of_mem F self_mem_Iic
    obtain ⟨a, ha, ha0⟩ := ((hF.tendsto_atBot.eventually (gt_mem_nhds hx0)).and
      (eventually_le_atBot y)).exists
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc ha0 hF.contDiff.continuous.continuousOn
      ⟨ha.le, hlt.le⟩
    exact mem_image_of_mem F ht.2

/-- The right derivative of `G` is positive inside the interval. -/
private lemma rightDeriv_pos {b x : ℝ} (hG : ConvexOn ℝ (Icc 0 b) G) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 b, 0 < G x) (hx : x ∈ Ioo 0 b) : 0 < derivWithin G (Ioi x) x := by
  have hxi : x ∈ interior (Icc 0 b) := by rwa [interior_Icc]
  refine lt_of_lt_of_le ?_ ((hG.slope_le_leftDeriv_of_mem_interior
    (left_mem_Icc.2 (hx.1.trans hx.2).le) hxi hx.1).trans
    (hG.leftDeriv_le_rightDeriv_of_mem_interior hxi))
  rw [slope_def_field, hG0, sub_zero, sub_zero]
  exact div_pos (hGpos x ⟨hx.1, hx.2.le⟩) hx.1

/-- `G` is the integral of its right derivative. -/
private lemma setLIntegral_rightDeriv {b x : ℝ} (hG : ConvexOn ℝ (Icc 0 b) G)
    (hGc : ContinuousOn G (Icc 0 b)) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 b, 0 < G x)
    (hx : x ∈ Ioc 0 b) :
    ∫⁻ z in Ioc 0 x, ENNReal.ofReal (derivWithin G (Ioi z) z) = ENNReal.ofReal (G x) := by
  set g : ℝ → ℝ := fun z ↦ derivWithin G (Ioi z) z
  set e : ℕ → ℝ := fun n ↦ x / (n + 2)
  have he0 : ∀ n, 0 < e n := fun n ↦ div_pos hx.1 (by positivity)
  have he2 : ∀ n, e n ≤ x / 2 := fun n ↦
    div_le_div_of_nonneg_left hx.1.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have he : Tendsto e atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop x
  have hanti : Antitone e := fun i j hij ↦
    div_le_div_of_nonneg_left hx.1.le (by positivity) (by gcongr)
  have hmono : Monotone fun n ↦ Ioc (e n) (x - e n) := fun i j hij ↦
    Ioc_subset_Ioc (hanti hij) (sub_le_sub_left (hanti hij) x)
  have hU : ⋃ n, Ioc (e n) (x - e n) = Ioo 0 x := by
    apply Subset.antisymm
    · refine iUnion_subset fun n z hz ↦ ⟨(he0 n).trans hz.1, ?_⟩
      linarith [he0 n, hz.2]
    · intro z hz
      obtain ⟨n, hn⟩ := (he.eventually (gt_mem_nhds (lt_min hz.1 (sub_pos.2 hz.2)))).exists
      have h := lt_min_iff.1 hn
      exact mem_iUnion.2 ⟨n, h.1, by linarith [h.2]⟩
  have hstep : ∀ n, ∫⁻ z in Ioc (e n) (x - e n), ENNReal.ofReal (g z) =
      ENNReal.ofReal (G (x - e n) - G (e n)) := by
    intro n
    have hle : e n ≤ x - e n := by linarith [he2 n]
    have hsub : Icc (e n) (x - e n) ⊆ Ioo 0 b := fun z hz ↦
      ⟨(he0 n).trans_le hz.1, by linarith [hz.2, he0 n, hx.2]⟩
    have hmg : MonotoneOn g (Ioo 0 b) := by
      have h := hG.monotoneOn_rightDeriv
      rwa [interior_Icc] at h
    have hint : IntervalIntegrable g volume (e n) (x - e n) := by
      refine MonotoneOn.intervalIntegrable ?_
      rw [uIcc_of_le hle]
      exact hmg.mono hsub
    have hftc : ∫ z in (e n)..(x - e n), g z = G (x - e n) - G (e n) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle
        (hGc.mono (hsub.trans Ioo_subset_Icc_self)) (fun z hz ↦ ?_) hint
      have hz' : z ∈ interior (Icc 0 b) := by
        rw [interior_Icc]
        exact hsub (Ioo_subset_Icc_self hz)
      exact (hG.differentiableWithinAt_Ioi_of_mem_interior hz').hasDerivWithinAt
    rw [← hftc, intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hint)]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦ ?_
    exact (rightDeriv_pos hG hG0 hGpos (hsub (Ioc_subset_Icc_self hz))).le
  have h1 := tendsto_measure_iUnion_atTop
    (μ := volume.withDensity fun z ↦ ENNReal.ofReal (g z)) hmono
  rw [hU] at h1
  simp only [Function.comp_def, withDensity_apply _ measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioo, hstep] at h1
  rw [setLIntegral_congr Ioo_ae_eq_Ioc] at h1
  refine tendsto_nhds_unique h1 (ENNReal.tendsto_ofReal ?_)
  have hbI : Icc 0 x ⊆ Icc 0 b := Icc_subset_Icc_right hx.2
  have hc : ∀ (s : ℕ → ℝ) (c : ℝ), c ∈ Icc 0 x → (∀ n, s n ∈ Icc 0 x) →
      Tendsto s atTop (𝓝 c) → Tendsto (fun n ↦ G (s n)) atTop (𝓝 (G c)) :=
    fun s c hc hs hlim ↦ (hGc c (hbI hc)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ hbI (hs n)⟩)
  have hR := hc (fun n ↦ x - e n) x (right_mem_Icc.2 hx.1.le)
    (fun n ↦ ⟨by linarith [he2 n, hx.1], by linarith [he0 n]⟩)
    (by simpa using he.const_sub x)
  have hL := hc e 0 (left_mem_Icc.2 hx.1.le)
    (fun n ↦ ⟨(he0 n).le, by linarith [he2 n, hx.1]⟩) he
  simpa [hG0] using hR.sub hL

/-- `∫_{-∞}^y k = G(F(y))` for `y ≤ t₀`. -/
private lemma setLIntegral_kernel (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {y : ℝ} (hy : y ≤ t₀) :
    ∫⁻ t in Iic y, kernel F G t = ENNReal.ofReal (G (F y)) := by
  rw [← setLIntegral_rightDeriv hG hGc hG0 hGpos
    ⟨profile_pos hF y, hF.strictMono.monotone hy⟩, ← profile_image_Iic hF,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iic
      (fun t _ ↦ (profile_hasDerivAt hF t).hasDerivWithinAt) hF.strictMono.injective.injOn]
  exact lintegral_congr fun t ↦ by
    rw [abs_of_nonneg hF.strictMono.monotone.deriv_nonneg, kernel]

/-- **Layer cake** with the kernel `k`, for a function with values in `(-∞, t₀]`. -/
private lemma lintegral_comp_eq_kernel [SFinite m] (hu : AEMeasurable u m)
    (hle : ∀ᵐ x ∂m, u x ≤ t₀) (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {P : ℝ → ℝ≥0∞}
    (hP : ∀ t < t₀, m {x | t ≤ u x} = P t) (h0 : ∀ t, t₀ < t → m {x | t ≤ u x} = 0) :
    ∫⁻ x, ENNReal.ofReal (G (F (u x))) ∂m = ∫⁻ t in Iio t₀, kernel F G t * P t := by
  have h1 : ∫⁻ x, ENNReal.ofReal (G (F (u x))) ∂m =
      ∫⁻ x, (∫⁻ t in Iic (u x), kernel F G t) ∂m :=
    lintegral_congr_ae (hle.mono fun x hx ↦
      (setLIntegral_kernel hF hG hGc hG0 hGpos hx).symm)
  rw [h1, lintegral_setLIntegral_Iic_eq hu (measurable_kernel hF).aemeasurable,
    setLIntegral_congr Iio_ae_eq_Iic, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr_ae ((Measure.ae_ne volume t₀).mono fun t ht ↦ ?_)
  dsimp only
  rcases ht.lt_or_gt with h | h
  · rw [indicator_of_mem (mem_Iic.2 h.le), hP t h]
  · rw [indicator_of_notMem (mt mem_Iic.1 h.not_ge), h0 t h, mul_zero]

/-- `∫ k ρ < ∞` if `∫ F' ρ < ∞` and `ρ` is bounded near `t₀`. -/
private lemma setLIntegral_kernel_mul_ne_top (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {ρ : ℝ → ℝ≥0∞}
    (hρ : ∫⁻ t in Iio t₀, ENNReal.ofReal (deriv F t) * ρ t ≠ ⊤)
    (hbdd : ∀ s < t₀, ρ s ≠ ⊤ ∧ ∀ t ∈ Ico s t₀, ρ t ≤ ρ s) :
    ∫⁻ t in Iio t₀, kernel F G t * ρ t ≠ ⊤ := by
  set s := t₀ - 1
  have hs : s < t₀ := sub_one_lt t₀
  obtain ⟨hC, hρC⟩ := hbdd s hs
  set C := ENNReal.ofReal (derivWithin G (Ioi (F s)) (F s))
  rw [← Iio_union_Ico_eq_Iio hs.le]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
  · have hle : ∫⁻ t in Iio s, kernel F G t * ρ t ≤
        ∫⁻ t in Iio s, C * (ENNReal.ofReal (deriv F t) * ρ t) := by
      refine setLIntegral_mono' measurableSet_Iio fun t ht ↦ ?_
      have hmem : ∀ r < t₀, F r ∈ interior (Icc 0 (F t₀)) := fun r hr ↦ by
        rw [interior_Icc]
        exact ⟨profile_pos hF r, hF.strictMono hr⟩
      have h := hG.monotoneOn_rightDeriv (hmem t (ht.trans hs)) (hmem s hs)
        (hF.strictMono ht).le
      rw [kernel, mul_comm (ENNReal.ofReal (deriv F t)), mul_assoc]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hρ (lintegral_mono_set (Iio_subset_Iio hs.le)))
  · have hle : ∫⁻ t in Ico s t₀, kernel F G t * ρ t ≤ ∫⁻ t in Ico s t₀, kernel F G t * ρ s :=
      setLIntegral_mono' measurableSet_Ico fun t ht ↦ mul_le_mul_right (hρC t ht) _
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_mul_const' _ _ hC]
    have hk : ∫⁻ t in Iic t₀, kernel F G t ≠ ⊤ := by
      rw [setLIntegral_kernel hF hG hGc hG0 hGpos le_rfl]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top hk
      (lintegral_mono_set fun t ht ↦ ht.2.le)) hC

/-- Every interval below `t₀` has a set of positive measure where `k > 0`, so an almost everywhere
property of the points with `k ≠ 0` holds somewhere in it. -/
private lemma exists_of_ae_kernel (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {P : ℝ → Prop} {p q : ℝ} (hpq : p < q) (hq : q ≤ t₀)
    (h : ∀ᵐ t, t ∈ Iio t₀ → kernel F G t ≠ 0 → P t) : ∃ t ∈ Ioo p q, P t := by
  by_contra hcon
  have hopen : IsOpen (Ioo p q ∩ {t | 0 < deriv F t}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const (hF.contDiff.continuous_deriv le_rfl))
  obtain ⟨t, ht, hslope⟩ := exists_deriv_eq_slope F hpq hF.contDiff.continuous.continuousOn
    (hF.contDiff.differentiable one_ne_zero).differentiableOn
  have ht' : 0 < deriv F t := hslope ▸ div_pos (sub_pos.2 (hF.strictMono hpq)) (sub_pos.2 hpq)
  refine hopen.measure_ne_zero volume ⟨t, ht, ht'⟩ (measure_eq_zero_iff_ae_notMem.2 ?_)
  refine h.mono fun s hs hsm ↦ hcon ⟨s, hsm.1, hs (hsm.1.2.trans_le hq) ?_⟩
  refine mul_ne_zero (ENNReal.ofReal_pos.2 hsm.2).ne' (ENNReal.ofReal_pos.2 ?_).ne'
  exact rightDeriv_pos hG hG0 hGpos
    ⟨profile_pos hF s, hF.strictMono (hsm.1.2.trans_le hq)⟩

/-- Strict monotonicity of `∫ k ·`, if the inequality is strict on an interval. -/
private lemma setLIntegral_kernel_mul_lt (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x)
    {f g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Iio t₀)))
    (hfin : ∫⁻ t in Iio t₀, kernel F G t * f t ≠ ⊤) (hfg : ∀ t < t₀, f t ≤ g t) {p q : ℝ}
    (hpq : p < q) (hq : q ≤ t₀) (hlt : ∀ t ∈ Ioo p q, f t < g t) :
    ∫⁻ t in Iio t₀, kernel F G t * f t < ∫⁻ t in Iio t₀, kernel F G t * g t := by
  have hle : (fun t ↦ kernel F G t * f t) ≤ᵐ[volume.restrict (Iio t₀)]
      fun t ↦ kernel F G t * g t :=
    (ae_restrict_mem measurableSet_Iio).mono fun t ht ↦ mul_le_mul_right (hfg t ht) _
  refine (lintegral_mono_ae hle).lt_of_ne fun heq ↦ ?_
  have hae := ae_eq_of_ae_le_of_lintegral_le hle hfin
    ((measurable_kernel hF).aemeasurable.mul hg) heq.ge
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hae
  obtain ⟨t, ht, h⟩ := exists_of_ae_kernel (P := fun t ↦ f t = g t) hF hG hG0 hGpos hpq hq
    (hae.mono fun t h htm hk ↦
      (ENNReal.mul_right_inj hk (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)).1 (h htm))
  exact (hlt t ht).ne h

/-! ### The right-hand side of (5.1) -/

private lemma measurableSet_massInterval (a : ℝ≥0∞) : MeasurableSet (massInterval a) :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

/-- `|{s < a : s ≤ y}| = min(a, y)`. -/
private lemma volume_massInterval_inter_Iic (a : ℝ≥0∞) (y : ℝ) :
    volume (Iic y ∩ massInterval a) = min a (ENNReal.ofReal y) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have : Iic y ∩ massInterval ⊤ = Ioc 0 y := by
      ext s
      simp [massInterval, and_comm]
    rw [this, Real.volume_Ioc, sub_zero, min_eq_right le_top]
  have : massInterval a = Ioo 0 a.toReal := by
    ext s
    exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal hs.le ha
  rw [this]
  conv_rhs => rw [← ENNReal.ofReal_toReal ha]
  rcases lt_or_ge y a.toReal with h | h
  · have e : Iic y ∩ Ioo 0 a.toReal = Ioc 0 y := by
      ext s
      exact ⟨fun hs ↦ ⟨hs.2.1, hs.1⟩, fun hs ↦ ⟨hs.2, hs.1, hs.2.trans_lt h⟩⟩
    rw [e, Real.volume_Ioc, sub_zero, min_eq_right (ENNReal.ofReal_le_ofReal h.le)]
  · have e : Iic y ∩ Ioo 0 a.toReal = Ioo 0 a.toReal :=
      inter_eq_right.2 fun s hs ↦ hs.2.le.trans h
    rw [e, Real.volume_Ioo, sub_zero, min_eq_left (ENNReal.ofReal_le_ofReal h)]

/-- `∫_0^a G(F(ν⁻¹)) = ∫ k min(a, ν)`. -/
private lemma profileIntegral_eq (hF : IsNormalizedProfile F ν t₀)
    (hanti : StrictAntiOn ν (Iio t₀)) {V : ℝ≥0∞} (hbij : BijOn ν (Iio t₀) (massInterval V))
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} (ha : a ≤ V) :
    profileIntegral F G ν t₀ a =
      ∫⁻ t in Iio t₀, kernel F G t * min a (ENNReal.ofReal (ν t)) := by
  set w := Function.invFunOn ν (Iio t₀)
  have hsub : massInterval a ⊆ massInterval V := fun s hs ↦ ⟨hs.1, hs.2.trans_le ha⟩
  have hw : ∀ s ∈ massInterval a, w s < t₀ ∧ ν (w s) = s := fun s hs ↦
    ⟨Function.invFunOn_mem (hbij.surjOn (hsub hs)), Function.invFunOn_eq (hbij.surjOn (hsub hs))⟩
  have hwanti : AntitoneOn w (massInterval a) := fun r hr s hs hrs ↦
    (hanti.le_iff_ge (hw r hr).1 (hw s hs).1).1 (by rwa [(hw r hr).2, (hw s hs).2])
  have hwm : AEMeasurable w (volume.restrict (massInterval a)) :=
    aemeasurable_restrict_of_antitoneOn (measurableSet_massInterval a) hwanti
  have hset : ∀ t, volume.restrict (massInterval a) {s | t ≤ w s} =
      volume ({s | t ≤ w s} ∩ massInterval a) := fun t ↦
    Measure.restrict_apply' (measurableSet_massInterval a)
  refine lintegral_comp_eq_kernel (m := volume.restrict (massInterval a)) hwm
    ((ae_restrict_mem (measurableSet_massInterval a)).mono fun s hs ↦ (hw s hs).1.le) hF hG hGc
    hG0 hGpos (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have : {s | t ≤ w s} ∩ massInterval a = Iic (ν t) ∩ massInterval a := by
      ext s
      refine and_congr_left fun hs ↦ ?_
      have h := hanti.le_iff_ge (hw s hs).1 (show t ∈ Iio t₀ from ht)
      rw [(hw s hs).2] at h
      exact h.symm
    rw [hset, this, volume_massInterval_inter_Iic]
  · have : {s | t ≤ w s} ∩ massInterval a = ∅ :=
      eq_empty_of_forall_notMem fun s hs ↦ (hs.1.trans_lt (hw s hs.2).1).not_ge ht.le
    rw [hset, this, measure_empty]

private lemma lintegral_deriv_mul_nu (hF : IsNormalizedProfile F ν t₀) :
    ∫⁻ t in Iio t₀, ENNReal.ofReal (deriv F t) * ENNReal.ofReal (ν t) = 1 := by
  have h0 : ∀ᵐ t ∂volume.restrict (Iio t₀), 0 ≤ deriv F t * ν t :=
    (ae_restrict_mem measurableSet_Iio).mono fun t ht ↦
      mul_nonneg hF.strictMono.monotone.deriv_nonneg (hF.pos t ht).le
  have hi : IntegrableOn (fun t ↦ deriv F t * ν t) (Iio t₀) :=
    Integrable.of_integral_ne_zero (by rw [hF.integral_eq_one]; exact one_ne_zero)
  rw [← ENNReal.ofReal_one, ← hF.integral_eq_one, ofReal_integral_eq_lintegral_ofReal hi h0]
  exact lintegral_congr fun t ↦
    (ENNReal.ofReal_mul hF.strictMono.monotone.deriv_nonneg).symm

private lemma setLIntegral_kernel_mul_nu_ne_top (hF : IsNormalizedProfile F ν t₀)
    (hanti : StrictAntiOn ν (Iio t₀)) (hG : ConvexOn ℝ (Icc 0 (F t₀)) G)
    (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) :
    ∫⁻ t in Iio t₀, kernel F G t * ENNReal.ofReal (ν t) ≠ ⊤ :=
  setLIntegral_kernel_mul_ne_top hF hG hGc hG0 hGpos
    (by rw [lintegral_deriv_mul_nu hF]; exact ENNReal.one_ne_top) fun _ hs ↦
    ⟨ENNReal.ofReal_ne_top, fun _ ht ↦
      ENNReal.ofReal_le_ofReal (hanti.antitoneOn hs ht.2 ht.1)⟩

private lemma aemeasurable_ofReal_nu (hF : IsNormalizedProfile F ν t₀) :
    AEMeasurable (fun t ↦ ENNReal.ofReal (ν t)) (volume.restrict (Iio t₀)) :=
  (hF.continuousOn.aemeasurable measurableSet_Iio).ennreal_ofReal

/-! ### The left-hand side of (5.1) -/

/-- `∫_Ω G(F(u)) = ∫ k m(Ω ∩ {u ≥ t})`. -/
private lemma setLIntegral_eq_kernel (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (Ω : Set X) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m =
      ∫⁻ t in Iio t₀, kernel F G t * m.restrict Ω {x | t ≤ u x} := by
  have := sigmaFinite_of_measure_superlevel_lt_top hcr.lt_top
  have h0 := hcr.measure_eq_zero hF hnorm
  have hle : ∀ᵐ x ∂m, u x ≤ t₀ :=
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx ↦ (not_le.1 hx).le
  refine lintegral_comp_eq_kernel hcr.aemeasurable.restrict (ae_restrict_of_ae hle) hF hG hGc
    hG0 hGpos (fun _ _ ↦ rfl) fun t ht ↦ ?_
  refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
  exact (measure_mono (superlevel_subset ht.le)).trans h0.le

private lemma setLIntegral_kernel_mul_mu_ne_top (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) :
    ∫⁻ t in Iio t₀, kernel F G t * m {x | t ≤ u x} ≠ ⊤ := by
  have := sigmaFinite_of_measure_superlevel_lt_top hcr.lt_top
  refine setLIntegral_kernel_mul_ne_top hF hG hGc hG0 hGpos ?_ fun s _ ↦
    ⟨(hcr.lt_top s).ne, fun t ht ↦ measure_mono (superlevel_subset ht.1)⟩
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← hnorm, lintegral_ofReal_comp_eq_of_hasDerivAt hcr.aemeasurable (profile_hasDerivAt hF)
    (fun _ ↦ hF.strictMono.monotone.deriv_nonneg) hF.tendsto_atBot]
  exact setLIntegral_le_lintegral _ _

/-- **Theorem 1.3** in terms of the kernel: `∫ k μ ≤ ∫ k ν`, with equality only if `μ = ν` when
`G` is not linear. -/
private lemma kernel_mu_le_nu (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) :
    ∫⁻ t in Iio t₀, kernel F G t * m {x | t ≤ u x} ≤
        ∫⁻ t in Iio t₀, kernel F G t * ENNReal.ofReal (ν t) ∧
      (¬ IsLinearOn G (F t₀) →
        ∫⁻ t in Iio t₀, kernel F G t * m {x | t ≤ u x} =
          ∫⁻ t in Iio t₀, kernel F G t * ENNReal.ofReal (ν t) →
        ∀ t < t₀, m.real {x | t ≤ u x} = ν t) := by
  set w := Function.invFunOn ν (Iio t₀)
  set J := massInterval (m univ)
  have hw : ∀ s ∈ J, w s < t₀ ∧ ν (w s) = s := fun s hs ↦
    ⟨Function.invFunOn_mem (hbij.surjOn hs), Function.invFunOn_eq (hbij.surjOn hs)⟩
  have hwanti : AntitoneOn w J := fun r hr s hs hrs ↦
    (hanti.le_iff_ge (hw r hr).1 (hw s hs).1).1 (by rwa [(hw r hr).2, (hw s hs).2])
  have hwm : AEMeasurable w (volume.restrict J) :=
    aemeasurable_restrict_of_antitoneOn (measurableSet_massInterval _) hwanti
  have heq : ∀ t < t₀, volume.restrict J {s | t ≤ w s} = ENNReal.ofReal (ν t) := by
    intro t ht
    have : {s | t ≤ w s} ∩ J = Iic (ν t) ∩ J := by
      ext s
      refine and_congr_left fun hs ↦ ?_
      have h := hanti.le_iff_ge (hw s hs).1 (show t ∈ Iio t₀ from ht)
      rw [(hw s hs).2] at h
      exact h.symm
    rw [Measure.restrict_apply' (measurableSet_massInterval _), this,
      volume_massInterval_inter_Iic, min_eq_right (hbij.mapsTo ht).2.le]
  -- the right-hand side of (1.6) is the integral of `G(F(ν⁻¹))`
  have hR : extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) =
      ((∫⁻ t in Iio t₀, kernel F G t * ENNReal.ofReal (ν t) : ℝ≥0∞) : EReal) := by
    rw [← extIntegral_eq_of_measure_eq hwm hF heq hG hGc hG0]
    have hpos : ∀ᵐ s ∂volume.restrict J, 0 ≤ G (F (w s)) :=
      (ae_restrict_mem (measurableSet_massInterval _)).mono fun s hs ↦
        (hGpos _ ⟨profile_pos hF _, hF.strictMono.monotone (hw s hs).1.le⟩).le
    have hneg : ∫⁻ s in J, ENNReal.ofReal (-G (F (w s))) = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (hpos.mono fun s hs ↦
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 hs))
    have hprof := profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos (le_refl (m univ))
    have e : ∫⁻ t in Iio t₀, kernel F G t * min (m univ) (ENNReal.ofReal (ν t)) =
        ∫⁻ t in Iio t₀, kernel F G t * ENNReal.ofReal (ν t) :=
      setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by
        simp only [min_eq_right (hbij.mapsTo ht).2.le]
    rw [extIntegral, hneg, EReal.coe_ennreal_zero, sub_zero, ← e, ← hprof]
    rfl
  have hL : extIntegral m (fun x ↦ G (F (u x))) =
      ((∫⁻ t in Iio t₀, kernel F G t * m {x | t ≤ u x} : ℝ≥0∞) : EReal) := by
    have hle : ∀ᵐ x ∂m, u x ≤ t₀ :=
      (measure_eq_zero_iff_ae_notMem.1 (hcr.measure_eq_zero hF hnorm)).mono fun x hx ↦
        (not_le.1 hx).le
    have hneg : ∫⁻ x, ENNReal.ofReal (-G (F (u x))) ∂m = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (hle.mono fun x hx ↦
        ENNReal.ofReal_of_nonpos (neg_nonpos.2
          (hGpos _ ⟨profile_pos hF _, hF.strictMono.monotone hx⟩).le))
    have h := setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos univ
    rw [Measure.restrict_univ] at h
    rw [extIntegral, hneg, EReal.coe_ennreal_zero, sub_zero, h]
  refine ⟨?_, fun hlin h ↦ ?_⟩
  · have := hcr.extIntegral_le hF hnorm hG hGc hG0
    rwa [hL, hR, EReal.coe_ennreal_le_coe_ennreal_iff] at this
  · refine hcr.eq_of_extIntegral_eq hF hnorm hG hGc hG0 hlin (by rw [hL, hR, h]) ?_
    rw [hL]
    exact EReal.coe_ennreal_ne_bot _

private lemma antitone_ofReal_nu (hanti : StrictAntiOn ν (Iio t₀)) {s t : ℝ} (hst : s ≤ t)
    (ht : t < t₀) : ENNReal.ofReal (ν t) ≤ ENNReal.ofReal (ν s) :=
  ENNReal.ofReal_le_ofReal (hanti.antitoneOn (hst.trans_lt ht) ht hst)

/-- `ϕ(a) ≥ 0` and `ϕ(a) > 0` for `a > 0`, in the case (i) `a ≤ ν(t₁)` of the paper. -/
private lemma kernel_min_le_of_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} {t₁ : ℝ} (ht₁ : t₁ < t₀)
    (hlt : ∀ t, t₁ < t → t < t₀ → m {x | t ≤ u x} < ENNReal.ofReal (ν t))
    (ha : a ≤ ENNReal.ofReal (ν t₁)) :
    ∫⁻ t in Iio t₀, kernel F G t * min a (m {x | t ≤ u x}) ≤
        ∫⁻ t in Iio t₀, kernel F G t * min a (ENNReal.ofReal (ν t)) ∧
      (a ≠ 0 → ∫⁻ t in Iio t₀, kernel F G t * min a (m {x | t ≤ u x}) <
          ∫⁻ t in Iio t₀, kernel F G t * min a (ENNReal.ofReal (ν t))) := by
  have hle : ∀ t < t₀, min a (m {x | t ≤ u x}) ≤ min a (ENNReal.ofReal (ν t)) := by
    intro t ht
    rcases le_or_gt t t₁ with h | h
    · rw [min_eq_left (ha.trans (antitone_ofReal_nu hanti h ht₁))]
      exact min_le_left _ _
    · exact min_le_min_left _ (hlt t h ht).le
  refine ⟨setLIntegral_mono' measurableSet_Iio fun t ht ↦ mul_le_mul_right (hle t ht) _,
    fun ha0 ↦ ?_⟩
  have hev : ∀ᶠ t in 𝓝[<] t₀, ENNReal.ofReal (ν t) < a ∧ t ∈ Ioo t₁ t₀ := by
    have hlim : Tendsto (fun t ↦ ENNReal.ofReal (ν t)) (𝓝[<] t₀) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hF.tendsto_nhdsLT
    exact (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 ha0))).and (Ioo_mem_nhdsLT ht₁)
  obtain ⟨p, hp, hpt⟩ := hev.exists
  have hfin : ∫⁻ t in Iio t₀, kernel F G t * min a (m {x | t ≤ u x}) ≠ ⊤ :=
    ne_top_of_le_ne_top (setLIntegral_kernel_mul_mu_ne_top hcr hF hnorm hG hGc hG0 hGpos)
      (lintegral_mono fun t ↦ mul_le_mul_right (min_le_right _ _) _)
  refine setLIntegral_kernel_mul_lt hF hG hG0 hGpos
    (aemeasurable_const.min (aemeasurable_ofReal_nu hF)) hfin hle hpt.2 le_rfl fun t ht ↦ ?_
  have hta : ENNReal.ofReal (ν t) < a := (antitone_ofReal_nu hanti ht.1.le ht.2).trans_lt hp
  rw [min_eq_right hta.le]
  exact (min_le_right _ _).trans_lt (hlt t (hpt.1.trans ht.1) ht.2)

/-- `ϕ(a) ≥ 0` and `ϕ(a) > 0` for `a < |M|`, in the case (ii) `a > ν(t₁)` of the paper. -/
private lemma kernel_min_le_of_lt (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} {t₁ t₂ : ℝ}
    (hge : ∀ t ≤ t₁, ENNReal.ofReal (ν t) ≤ m {x | t ≤ u x})
    (hlt : ∀ t, t₁ < t → t < t₀ → m {x | t ≤ u x} < ENNReal.ofReal (ν t))
    (hgt : ∀ t < t₂, ENNReal.ofReal (ν t) < m {x | t ≤ u x})
    (ha : ENNReal.ofReal (ν t₁) < a) :
    ∫⁻ t in Iio t₀, kernel F G t * min a (m {x | t ≤ u x}) ≤
        ∫⁻ t in Iio t₀, kernel F G t * min a (ENNReal.ofReal (ν t)) ∧
      (a < m univ → ∫⁻ t in Iio t₀, kernel F G t * min a (m {x | t ≤ u x}) <
          ∫⁻ t in Iio t₀, kernel F G t * min a (ENNReal.ofReal (ν t))) := by
  set μ : ℝ → ℝ≥0∞ := fun t ↦ m {x | t ≤ u x}
  set n : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ν t)
  have hle : ∀ t < t₀, min a (μ t) + n t ≤ min a (n t) + μ t := by
    intro t ht
    rcases le_or_gt t t₁ with h | h
    · rcases le_total a (n t) with h' | h'
      · rw [min_eq_left h', min_eq_left (h'.trans (hge t h))]
        exact add_le_add le_rfl (hge t h)
      · rw [min_eq_right h', add_comm (n t)]
        exact add_le_add (min_le_right _ _) le_rfl
    · have hna : n t ≤ a := (antitone_ofReal_nu hanti h.le ht).trans ha.le
      rw [min_eq_right hna, min_eq_right ((hlt t h ht).le.trans hna), add_comm]
  have hsum : ∀ f g : ℝ → ℝ≥0∞, AEMeasurable g (volume.restrict (Iio t₀)) →
      ∫⁻ t in Iio t₀, kernel F G t * (f t + g t) =
        (∫⁻ t in Iio t₀, kernel F G t * f t) + ∫⁻ t in Iio t₀, kernel F G t * g t := by
    intro f g hg
    simp only [mul_add]
    exact lintegral_add_right' _ ((measurable_kernel hF).aemeasurable.mul hg)
  have hμm : AEMeasurable μ (volume.restrict (Iio t₀)) :=
    (Antitone.measurable fun s t hst ↦ measure_mono (superlevel_subset hst)).aemeasurable
  have hνm : AEMeasurable n (volume.restrict (Iio t₀)) := aemeasurable_ofReal_nu hF
  have h13 : ∫⁻ t in Iio t₀, kernel F G t * μ t ≤ ∫⁻ t in Iio t₀, kernel F G t * n t :=
    (kernel_mu_le_nu hcr hF hanti hbij hnorm hG hGc hG0 hGpos).1
  have hνfin : ∫⁻ t in Iio t₀, kernel F G t * n t ≠ ⊤ :=
    setLIntegral_kernel_mul_nu_ne_top hF hanti hG hGc hG0 hGpos
  have hfin : ∫⁻ t in Iio t₀, kernel F G t * (min a (μ t) + n t) ≠ ⊤ := by
    rw [hsum _ _ hνm]
    refine ENNReal.add_ne_top.2 ⟨?_, hνfin⟩
    exact ne_top_of_le_ne_top (setLIntegral_kernel_mul_mu_ne_top hcr hF hnorm hG hGc hG0 hGpos)
      (lintegral_mono fun t ↦ mul_le_mul_right (min_le_right _ _) _)
  have hgm : AEMeasurable (fun t ↦ min a (n t) + μ t) (volume.restrict (Iio t₀)) :=
    (aemeasurable_const.min hνm).add hμm
  refine ⟨?_, fun haV ↦ ?_⟩
  · have h : ∫⁻ t in Iio t₀, kernel F G t * (min a (μ t) + n t) ≤
        ∫⁻ t in Iio t₀, kernel F G t * (min a (n t) + μ t) :=
      setLIntegral_mono' measurableSet_Iio fun t ht ↦ mul_le_mul_right (hle t ht) _
    rw [hsum _ _ hνm, hsum _ _ hμm] at h
    exact (ENNReal.add_le_add_iff_right hνfin).1 (h.trans (add_le_add le_rfl h13))
  · obtain ⟨s, has, hsV⟩ := exists_between haV
    have hstop : s ≠ ⊤ := ne_top_of_lt hsV
    have hsJ : s.toReal ∈ massInterval (m univ) :=
      ⟨ENNReal.toReal_pos (ne_bot_of_gt has) hstop, by rwa [ENNReal.ofReal_toReal hstop]⟩
    obtain ⟨r, hr, hνr⟩ := hbij.surjOn hsJ
    set q := min r t₂
    have hq : q ≤ t₀ := (min_le_left _ _).trans (le_of_lt hr)
    have hstrict : ∀ t ∈ Ioo (q - 1) q, min a (μ t) + n t < min a (n t) + μ t := by
      intro t ht
      have htr : t ≤ r := ht.2.le.trans (min_le_left _ _)
      have han : a < n t := by
        refine has.trans_le ?_
        rw [← ENNReal.ofReal_toReal hstop, ← hνr]
        exact antitone_ofReal_nu hanti htr hr
      have hnμ : n t < μ t := hgt t (ht.2.trans_le (min_le_right _ _))
      rw [min_eq_left han.le, min_eq_left (han.trans hnμ).le]
      exact (ENNReal.add_lt_add_iff_left (ne_top_of_lt han)).2 hnμ
    have h := setLIntegral_kernel_mul_lt hF hG hG0 hGpos hgm hfin hle (sub_one_lt q) hq hstrict
    rw [hsum _ _ hνm, hsum _ _ hμm] at h
    exact (ENNReal.add_lt_add_iff_right hνfin).1 (h.trans_le (add_le_add le_rfl h13))

/-- The function `ϕ` of the paper is nonnegative, and positive for `0 < a < |M|` if `μ ≠ ν`. -/
private lemma kernel_min_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (a : ℝ≥0∞) :
    ∫⁻ t in Iio t₀, kernel F G t * min a (m {x | t ≤ u x}) ≤
        ∫⁻ t in Iio t₀, kernel F G t * min a (ENNReal.ofReal (ν t)) ∧
      ((∃ t < t₀, m.real {x | t ≤ u x} ≠ ν t) → a ≠ 0 → a < m univ →
        ∫⁻ t in Iio t₀, kernel F G t * min a (m {x | t ≤ u x}) <
          ∫⁻ t in Iio t₀, kernel F G t * min a (ENNReal.ofReal (ν t))) := by
  have hofReal : ∀ t, ENNReal.ofReal (m.real {x | t ≤ u x}) = m {x | t ≤ u x} := fun t ↦
    ofReal_measureReal (hcr.lt_top t).ne
  by_cases hne : ∃ t < t₀, m.real {x | t ≤ u x} ≠ ν t
  swap
  · push Not at hne
    refine ⟨(setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_).le, fun h ↦ absurd h ?_⟩
    · have h : m {x | t ≤ u x} = ENNReal.ofReal (ν t) := by rw [← hofReal, hne t ht]
      simp only [h]
    · exact fun ⟨t, ht, h⟩ ↦ h (hne t ht)
  obtain ⟨t₁, ht₁, h1, h2, t₂, _, h3⟩ := hcr.exists_crossing hF hnorm hne
  have hge : ∀ t ≤ t₁, ENNReal.ofReal (ν t) ≤ m {x | t ≤ u x} := fun t ht ↦
    hofReal t ▸ ENNReal.ofReal_le_ofReal (h1 t ht)
  have hlt : ∀ t, t₁ < t → t < t₀ → m {x | t ≤ u x} < ENNReal.ofReal (ν t) := fun t h h' ↦
    hofReal t ▸ (ENNReal.ofReal_lt_ofReal_iff (hF.pos t h')).2 (h2 t h h')
  rcases le_or_gt a (ENNReal.ofReal (ν t₁)) with ha | ha
  · have h := kernel_min_le_of_le hcr hF hanti hnorm hG hGc hG0 hGpos ht₁ hlt ha
    exact ⟨h.1, fun _ ha0 _ ↦ h.2 ha0⟩
  · have h := kernel_min_le_of_lt (t₂ := min t₂ t₀) hcr hF hanti hbij hnorm hG hGc hG0 hGpos
      hge hlt (fun t ht ↦ ?_) ha
    · exact ⟨h.1, fun _ _ haV ↦ h.2 haV⟩
    have hlt₂ := h3 t (ht.trans_le (min_le_left _ _))
    rw [← hofReal]
    exact (ENNReal.ofReal_lt_ofReal_iff
      ((hF.pos t (ht.trans_le (min_le_right _ _))).trans hlt₂)).2 hlt₂

private lemma restrict_superlevel_le_min (Ω : Set X) (t : ℝ) :
    m.restrict Ω {x | t ≤ u x} ≤ min (m Ω) (m {x | t ≤ u x}) :=
  le_min ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
    (Measure.restrict_apply_le _ _)

/-- If `∫ k m(Ω ∩ {u ≥ t})` attains a finite upper bound `∫ k P`, then they agree a.e. where
`k ≠ 0`. -/
private lemma ae_eq_of_setLIntegral_kernel_le (hF : IsNormalizedProfile F ν t₀)
    {P Q : ℝ → ℝ≥0∞} (hP : AEMeasurable P (volume.restrict (Iio t₀)))
    (hle : ∀ t, Q t ≤ P t) (hfin : ∫⁻ t in Iio t₀, kernel F G t * Q t ≠ ⊤)
    (h : ∫⁻ t in Iio t₀, kernel F G t * P t ≤ ∫⁻ t in Iio t₀, kernel F G t * Q t) :
    ∀ᵐ t, t ∈ Iio t₀ → kernel F G t ≠ 0 → Q t = P t := by
  have hae := ae_eq_of_ae_le_of_lintegral_le
    (ae_of_all (volume.restrict (Iio t₀)) fun t ↦ mul_le_mul_right (hle t) (kernel F G t))
    hfin ((measurable_kernel hF).aemeasurable.mul hP) h
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hae
  exact hae.mono fun t h htm hk ↦ (ENNReal.mul_right_inj hk
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 (h htm)

/-- **Theorem 5.1**, the inequality (5.1), for distribution functions. -/
theorem SingleCrossing.setLIntegral_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (Ω : Set X) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m ≤ profileIntegral F G ν t₀ (m Ω) := by
  have haV : m Ω ≤ m univ := measure_mono (subset_univ Ω)
  rw [setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos,
    profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos haV]
  refine le_trans (lintegral_mono fun t ↦ ?_)
    (kernel_min_le hcr hF hanti hbij hnorm hG hGc hG0 hGpos (m Ω)).1
  exact mul_le_mul_right (restrict_superlevel_le_min Ω t) _

/-- The right-hand side of (5.1) is finite. -/
theorem IsNormalizedProfile.profileIntegral_lt_top (hF : IsNormalizedProfile F ν t₀)
    (hanti : StrictAntiOn ν (Iio t₀)) {V : ℝ≥0∞} (hbij : BijOn ν (Iio t₀) (massInterval V))
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} (ha : a ≤ V) :
    profileIntegral F G ν t₀ a < ⊤ := by
  rw [profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos ha]
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_)
    (setLIntegral_kernel_mul_nu_ne_top hF hanti hG hGc hG0 hGpos).lt_top
  exact mul_le_mul_right (min_le_right _ _) _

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
  have haV : m Ω ≤ m univ := h1.le
  have hatop : m Ω ≠ ⊤ := ne_top_of_lt h1
  have haJ : (m Ω).toReal ∈ massInterval (m univ) :=
    ⟨ENNReal.toReal_pos h0 hatop, by rwa [ENNReal.ofReal_toReal hatop]⟩
  set r := Function.invFunOn ν (Iio t₀) (m Ω).toReal
  have hr : r < t₀ := Function.invFunOn_mem (hbij.surjOn haJ)
  have hνr : ENNReal.ofReal (ν r) = m Ω := by
    rw [Function.invFunOn_eq (hbij.surjOn haJ), ENNReal.ofReal_toReal hatop]
  have hofReal : ∀ t, ENNReal.ofReal (m.real {x | t ≤ u x}) = m {x | t ≤ u x} := fun t ↦
    ofReal_measureReal (hcr.lt_top t).ne
  rw [setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos,
    profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos haV]
  constructor
  · intro heq
    have hmin := kernel_min_le hcr hF hanti hbij hnorm hG hGc hG0 hGpos (m Ω)
    have hQ : ∫⁻ t in Iio t₀, kernel F G t * m.restrict Ω {x | t ≤ u x} ≤
        ∫⁻ t in Iio t₀, kernel F G t * min (m Ω) (m {x | t ≤ u x}) :=
      lintegral_mono fun t ↦ mul_le_mul_right (restrict_superlevel_le_min Ω t) _
    have hμν : ∀ t < t₀, m.real {x | t ≤ u x} = ν t := by
      by_contra hne
      push Not at hne
      exact (hQ.trans_lt (hmin.2 hne h0 h1)).ne heq
    have hμ : ∀ t < t₀, m {x | t ≤ u x} = ENNReal.ofReal (ν t) := fun t ht ↦ by
      rw [← hofReal, hμν t ht]
    refine ⟨hμν, ?_⟩
    have hfin : ∫⁻ t in Iio t₀, kernel F G t * m.restrict Ω {x | t ≤ u x} ≠ ⊤ := by
      rw [heq, ← profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos haV]
      exact (hF.profileIntegral_lt_top hanti hbij hG hGc hG0 hGpos haV).ne
    have hae := ae_eq_of_setLIntegral_kernel_le hF
      (aemeasurable_const.min (aemeasurable_ofReal_nu hF))
      (fun t ↦ (restrict_superlevel_le_min Ω t).trans (min_le_min_left _
        (show m {x | t ≤ u x} ≤ ENNReal.ofReal (ν t) from ?_))) hfin heq.ge
    swap
    · rcases lt_or_ge t t₀ with ht | ht
      · exact (hμ t ht).le
      · refine (measure_mono (superlevel_subset ht)).trans ?_
        rw [hcr.measure_eq_zero hF hnorm]
        exact zero_le
    have hfull : ∀ t < r, ∀ᵐ x ∂m, x ∈ Ω → t ≤ u x := by
      intro t ht
      obtain ⟨s, hs, hQs⟩ := exists_of_ae_kernel hF hG hG0 hGpos ht hr.le hae
      have hs₀ : s < t₀ := hs.2.trans hr
      have hsa : m Ω ≤ ENNReal.ofReal (ν s) :=
        hνr ▸ ENNReal.ofReal_le_ofReal (hanti.antitoneOn hs₀ hr hs.2.le)
      rw [min_eq_left hsa] at hQs
      have h : m.restrict Ω {x | t ≤ u x}ᶜ = 0 := by
        have hfin' : m.restrict Ω {x | s ≤ u x} ≠ ⊤ := hQs ▸ hatop
        have hc := measure_compl₀ (nullMeasurableSet_le aemeasurable_const
          hcr.aemeasurable.restrict : NullMeasurableSet {x | s ≤ u x} (m.restrict Ω)) hfin'
        rw [Measure.restrict_apply_univ _, hQs, tsub_self] at hc
        exact measure_mono_null (compl_subset_compl.2 (superlevel_subset hs.1.le)) hc
      exact (ae_restrict_iff' hΩ).1 (ae_iff.2 h)
    have hsub : Ω ≤ᵐ[m] {x | r ≤ u x} := by
      have hall : ∀ᵐ x ∂m, ∀ n : ℕ, x ∈ Ω → r - 1 / (n + 1) ≤ u x :=
        ae_all_iff.2 fun n ↦ hfull _ (sub_lt_self r Nat.one_div_pos_of_nat)
      refine hall.mono fun x hx hxΩ ↦ show r ≤ u x from ?_
      have hlim : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub r
      exact le_of_tendsto' hlim fun n ↦ hx n hxΩ
    exact ae_eq_of_ae_subset_of_measure_ge hsub (by rw [hμ r hr, hνr]) hΩ.nullMeasurableSet
      (hcr.lt_top r).ne
  · rintro ⟨hμν, hΩr⟩
    refine setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    have hmax : max t r < t₀ := max_lt ht hr
    have h : m.restrict Ω {x | t ≤ u x} = m {x | max t r ≤ u x} := by
      rw [Measure.restrict_congr_set hΩr, Measure.restrict_apply₀
        (nullMeasurableSet_le aemeasurable_const hcr.aemeasurable.restrict)]
      congr 1
      ext x
      exact max_le_iff.symm
    have hν : ν (max t r) = min (ν t) (ν r) :=
      (show AntitoneOn ν (Iio t₀) from hanti.antitoneOn).map_max ht hr
    rw [h, ← hofReal, hμν _ hmax, hν, ENNReal.ofReal_min, hνr, min_comm]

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
  have hofReal : ∀ t, ENNReal.ofReal (m.real {x | t ≤ u x}) = m {x | t ≤ u x} := fun t ↦
    ofReal_measureReal (hcr.lt_top t).ne
  have h13 := kernel_mu_le_nu hcr hF hanti hbij hnorm hG hGc hG0 hGpos
  have hprof : ∫⁻ t in Iio t₀, kernel F G t * min (m Ω) (ENNReal.ofReal (ν t)) =
      ∫⁻ t in Iio t₀, kernel F G t * ENNReal.ofReal (ν t) :=
    setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by
      simp only [h1, min_eq_right (hbij.mapsTo ht).2.le]
  rw [setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos,
    profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos h1.le, hprof]
  constructor
  · intro heq
    have hQ : ∫⁻ t in Iio t₀, kernel F G t * m.restrict Ω {x | t ≤ u x} ≤
        ∫⁻ t in Iio t₀, kernel F G t * m {x | t ≤ u x} :=
      lintegral_mono fun t ↦ mul_le_mul_right (Measure.restrict_apply_le _ _) _
    have hμν := h13.2 hlin (le_antisymm h13.1 (heq.ge.trans hQ))
    refine ⟨hμν, ?_⟩
    have hfin : ∫⁻ t in Iio t₀, kernel F G t * m.restrict Ω {x | t ≤ u x} ≠ ⊤ :=
      heq ▸ setLIntegral_kernel_mul_nu_ne_top hF hanti hG hGc hG0 hGpos
    have hae := ae_eq_of_setLIntegral_kernel_le (P := fun t ↦ m {x | t ≤ u x}) hF
      (Antitone.measurable fun s t hst ↦
        measure_mono (superlevel_subset hst)).aemeasurable
      (fun t ↦ Measure.restrict_apply_le _ _) hfin (h13.1.trans heq.ge)
    have hfull : ∀ t < t₀, ∀ᵐ x ∂m, t ≤ u x → x ∈ Ω := by
      intro t ht
      obtain ⟨s, hs, hQs⟩ := exists_of_ae_kernel hF hG hG0 hGpos (sub_one_lt t) ht.le hae
      rw [Measure.restrict_apply₀ (nullMeasurableSet_le aemeasurable_const
        hcr.aemeasurable.restrict)] at hQs
      have h : {x | s ≤ u x} ∩ Ω =ᵐ[m] {x | s ≤ u x} :=
        ae_eq_of_subset_of_measure_ge inter_subset_left hQs.ge
          ((nullMeasurableSet_le aemeasurable_const hcr.aemeasurable).inter
            hΩ.nullMeasurableSet)
          (hcr.lt_top s).ne
      filter_upwards [eventuallyEqSet_iff.1 h] with x hx hxt
      exact (hx.2 (hs.2.le.trans hxt)).2
    have hall : ∀ᵐ x ∂m, ∀ n : ℕ, t₀ - 1 - n ≤ u x → x ∈ Ω :=
      ae_all_iff.2 fun n ↦ hfull _ (by linarith [n.cast_nonneg (α := ℝ)])
    refine eventuallyEqSet_univ.2 (hall.mono fun x hx ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (t₀ - 1 - u x)
    exact hx n (by linarith)
  · rintro ⟨hμν, hΩu⟩
    refine setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    simp only [Measure.restrict_congr_set hΩu, Measure.restrict_univ, ← hofReal, hμν t ht]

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
  obtain ⟨c, hc⟩ := hlin
  have hb := profile_pos hF t₀
  have hc0 : 0 < c :=
    pos_of_mul_pos_left (hc _ (right_mem_Icc.2 hb.le) ▸ hGpos _ (right_mem_Ioc.2 hb)) hb.le
  have hG : ConvexOn ℝ (Icc 0 (F t₀)) G :=
    ((LinearMap.mulLeft ℝ c).convexOn (convex_Icc _ _)).congr fun x hx ↦ (hc x hx).symm
  have hGc : ContinuousOn G (Icc 0 (F t₀)) := (continuousOn_const.mul continuousOn_id).congr hc
  have hG0 : G 0 = 0 := by rw [hc 0 (left_mem_Icc.2 hb.le), mul_zero]
  have hle : ∀ᵐ x ∂m, u x ≤ t₀ :=
    (measure_eq_zero_iff_ae_notMem.1 (hcr.measure_eq_zero hF hnorm)).mono fun x hx ↦
      (not_le.1 hx).le
  have hGF : (fun x ↦ ENNReal.ofReal (G (F (u x)))) =ᵐ[m]
      fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (F (u x)) := hle.mono fun x hx ↦ by
    simp only [hc _ ⟨(profile_pos hF _).le, hF.strictMono.monotone hx⟩,
      ENNReal.ofReal_mul hc0.le]
  have htot : ∫⁻ x, ENNReal.ofReal (G (F (u x))) ∂m = ENNReal.ofReal c := by
    rw [lintegral_congr_ae hGF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hnorm, mul_one]
  have hprof : profileIntegral F G ν t₀ (m Ω) = ENNReal.ofReal c := by
    rw [profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos h1.le]
    have e : EqOn (fun t ↦ kernel F G t * min (m Ω) (ENNReal.ofReal (ν t)))
        (fun t ↦ ENNReal.ofReal c * (ENNReal.ofReal (deriv F t) * ENNReal.ofReal (ν t)))
        (Iio t₀) := by
      intro t ht
      have htF : F t ∈ Ioo 0 (F t₀) := ⟨profile_pos hF t, hF.strictMono ht⟩
      have hd : derivWithin G (Ioi (F t)) (F t) = c := by
        have h : G =ᶠ[𝓝 (F t)] fun x ↦ c * x :=
          (isOpen_Ioo.eventually_mem htF).mono fun x hx ↦ hc x (Ioo_subset_Icc_self hx)
        rw [(h.filter_mono nhdsWithin_le_nhds).derivWithin_eq h.self_of_nhds]
        exact ((hasDerivAt_const_mul c).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi _)
      simp only [kernel, hd, h1, min_eq_right (hbij.mapsTo ht).2.le]
      ring
    rw [setLIntegral_congr_fun measurableSet_Iio e,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_deriv_mul_nu hF, mul_one]
  rw [hprof]
  constructor
  · intro heq
    have h := lintegral_add_compl (μ := m) (fun x ↦ ENNReal.ofReal (G (F (u x)))) hΩ
    rw [heq, htot] at h
    have h0 : ∫⁻ x in Ωᶜ, ENNReal.ofReal (G (F (u x))) ∂m = 0 :=
      (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
    have hm : AEMeasurable (fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (F (u x))) m :=
      (hF.contDiff.continuous.measurable.comp_aemeasurable
        hcr.aemeasurable).ennreal_ofReal.const_mul _
    rw [lintegral_congr_ae (ae_restrict_of_ae hGF), lintegral_eq_zero_iff' hm.restrict,
      Filter.EventuallyEq, ae_restrict_iff' hΩ.compl] at h0
    refine eventuallyEqSet_univ.2 (h0.mono fun x hx ↦ by_contra fun hxΩ ↦ ?_)
    exact (mul_ne_zero (ENNReal.ofReal_pos.2 hc0).ne'
      (ENNReal.ofReal_pos.2 (profile_pos hF _)).ne') (hx hxΩ)
  · intro h
    rw [Measure.restrict_congr_set h, Measure.restrict_univ, htot]

end Monotonicity
