/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Distribution
public import Monotonicity.Rearrangement

/-!
# The main theorems

Theorems 1.1, 1.2, 1.3 and 5.1 of the paper, with Remarks 1.4 and 2.1.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable [Nontrivial E] {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ} {h : ℝ → ℝ}

/-- Theorem 1.2 gives the hypothesis of the theorems of `Monotonicity.Crossing`: the distribution
function of `u` crosses a solution of (1.3) at most once. -/
theorem IsSuperlevelAdmissible.singleCrossing (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U ⊥ c) {ν : ℝ → ℝ} {t₀ : ℝ}
    (hν : IsODESolution h c ν (Iio t₀))
    (hνV : ∀ t < t₀, ν t ∈ massInterval (riemannianVolume I M univ)) :
    SingleCrossing ((riemannianVolume I M).restrict U) u ν t₀ := by
  sorry

/-- **Theorem 1.1.** Let `u` be a Morse function of class `C²` with compact superlevel sets and
`Δu ≥ -c`. Then `μ(t) = |{u ≥ t}|` is locally absolutely continuous and `μ' ≤ -H(μ) / (c μ)` for
almost all `t < t₀ = sup u`. -/
theorem theorem1_1 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hmorse : ∀ x, mfderiv I 𝓘(ℝ) u x = 0 → IsManifoldNondegenerateCriticalPoint I u x)
    (hcomp : ∀ t : ℝ, IsCompact {x | t ≤ u x}) (hΔ : ∀ x, -c ≤ laplaceBeltrami I u x) :
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval (superlevelVolume I u univ) a b) ∧
      ∀ᵐ t : ℝ, (∃ x, t < u x) → ∃ d, HasDerivAt (superlevelVolume I u univ) d t ∧
        d ≤ -(h (superlevelVolume I u univ t) / (c * superlevelVolume I u univ t)) := by
  sorry

/-- **Theorem 1.2.** Let `u` be of class `C²` with compact superlevel sets and `Δu ≥ -c`. For
`t₁ < t₂ < t₀ = sup u`, the solution of (1.3) with `g(t₂) = μ(t₂)` exists on `[t₁, t₂]`, and
`g(t₁) ≤ μ(t₁)`. If `M` is compact, its dimension must be at least `2`. -/
theorem theorem1_2 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hdim : CompactSpace M → 2 ≤ finrank ℝ E) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hcomp : ∀ t : ℝ, IsCompact {x | t ≤ u x}) (hΔ : ∀ x, -c ≤ laplaceBeltrami I u x)
    {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (h2 : ∃ x, t₂ < u x) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume I u univ t₂ ∧ IsODESolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume I u univ t := by
  sorry

/-- **Theorem 1.3**, with Remark 1.4: `u` is of class `C²` on an open set `U`, with compact
superlevel sets and `Δu ≥ -c`. Here `U = M`, or `U = {u > -∞}` for a function with values in
`[-∞, ∞)`. The function `μ₀` is a solution of (1.3) on `(-∞, t₀)`, with `∫ F' μ₀ = 1` and limit `0`
at `t₀`; the condition `μ₀ < |M|` loses nothing in dimension at least `2`. Then `u ≤ t₀`, the
inequality (1.6) holds, and if `G` is not linear there is equality only if the two sides are `-∞` or
`μ = μ₀`. -/
theorem theorem1_3 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U ⊥ c) {F G μ₀ : ℝ → ℝ} {t₀ : ℝ} (hF : ContDiff ℝ 1 F)
    (hFm : StrictMono F) (hF0 : Tendsto F atBot (𝓝 0)) (hG : ConvexOn ℝ (Icc 0 (F t₀)) G)
    (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hnorm : ∫⁻ x in U, ENNReal.ofReal (F (u x)) ∂riemannianVolume I M = 1)
    (hμ : IsODESolution h c μ₀ (Iio t₀))
    (hμV : ∀ t < t₀, μ₀ t ∈ massInterval (riemannianVolume I M univ))
    (hμ0 : Tendsto μ₀ (𝓝[<] t₀) (𝓝 0)) (hμ1 : ∫ t in Iio t₀, deriv F t * μ₀ t = 1) :
    (∀ x ∈ U, u x ≤ t₀) ∧
      extIntegral ((riemannianVolume I M).restrict U) (fun x ↦ G (F (u x))) ≤
        extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * μ₀ t) ∧
      (¬ IsLinearOn G (F t₀) →
        extIntegral ((riemannianVolume I M).restrict U) (fun x ↦ G (F (u x))) =
          extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * μ₀ t) →
        extIntegral ((riemannianVolume I M).restrict U) (fun x ↦ G (F (u x))) = ⊥ ∨
          ∀ t < t₀, superlevelVolume I u U t = μ₀ t) := by
  sorry

/-- **Theorem 5.1.** Under the assumptions of Theorem 1.3, with `|M \ U| = 0` and `G > 0` on
`(0, F(t₀)]`, the inequality (5.1) holds for every measurable set `Ω`. For `0 < |Ω| < |M|` there is
equality if and only if `μ = μ₀` and `Ω` is a superlevel set of `u`, up to null sets. For
`|Ω| = |M|` the same holds with `Ω = M` if `G` is not linear; if `G` is linear, there is equality
for every `u`. -/
theorem theorem5_1 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U ⊥ c) (hU : riemannianVolume I M Uᶜ = 0)
    {F G μ₀ : ℝ → ℝ} {t₀ : ℝ} (hF : ContDiff ℝ 1 F)
    (hFm : StrictMono F) (hF0 : Tendsto F atBot (𝓝 0)) (hG : ConvexOn ℝ (Icc 0 (F t₀)) G)
    (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x)
    (hnorm : ∫⁻ x in U, ENNReal.ofReal (F (u x)) ∂riemannianVolume I M = 1)
    (hμ : IsODESolution h c μ₀ (Iio t₀))
    (hμV : ∀ t < t₀, μ₀ t ∈ massInterval (riemannianVolume I M univ))
    (hμ0 : Tendsto μ₀ (𝓝[<] t₀) (𝓝 0)) (hμ1 : ∫ t in Iio t₀, deriv F t * μ₀ t = 1)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂riemannianVolume I M ≤
        profileIntegral F G μ₀ t₀ (riemannianVolume I M Ω) ∧
      (riemannianVolume I M Ω ≠ 0 → riemannianVolume I M Ω < riemannianVolume I M univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂riemannianVolume I M =
            profileIntegral F G μ₀ t₀ (riemannianVolume I M Ω) ↔
          (∀ t < t₀, superlevelVolume I u U t = μ₀ t) ∧ Ω =ᵐ[riemannianVolume I M]
            {x | Function.invFunOn μ₀ (Iio t₀) (riemannianVolume I M Ω).toReal ≤ u x})) ∧
      (¬ IsLinearOn G (F t₀) → riemannianVolume I M Ω = riemannianVolume I M univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂riemannianVolume I M =
            profileIntegral F G μ₀ t₀ (riemannianVolume I M Ω) ↔
          (∀ t < t₀, superlevelVolume I u U t = μ₀ t) ∧ Ω =ᵐ[riemannianVolume I M] univ)) ∧
      (IsLinearOn G (F t₀) → riemannianVolume I M Ω = riemannianVolume I M univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂riemannianVolume I M =
            profileIntegral F G μ₀ t₀ (riemannianVolume I M Ω) ↔
          Ω =ᵐ[riemannianVolume I M] univ)) := by
  sorry

end Monotonicity
