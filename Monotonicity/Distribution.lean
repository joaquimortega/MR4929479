/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.ODE
public import Monotonicity.Geometry.Morse
public import Monotonicity.Geometry.SmallBalls
public import TauCeti.Geometry.Manifold.Morse.Generic.Basic

/-!
# Theorems 1.1 and 1.2

Theorem 1.2 for functions of class `C²`, by approximation with smooth Morse functions as in the
Appendix of the paper, and Theorem 1.1 for Morse functions of class `C²`. The versions on an open
set and above a level contain Remark 2.1.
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

/-- Approximation of `u` by a smooth Morse function `w`, near a superlevel set. -/
theorem IsSuperlevelAdmissible.exists_isMorseC2On_near (hu : IsSuperlevelAdmissible I u U τ c)
    {a : ℝ} (ha : τ < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : M → ℝ) (W : Set M), W ⊆ U ∧ {x ∈ U | a ≤ u x} ⊆ W ∧ ContMDiffOn I 𝓘(ℝ) ∞ w W ∧
      IsMorseC2On I w W ∧ (∀ x ∈ W, |w x - u x| < δ) ∧
      IsSuperlevelAdmissible I w W ((a + δ : ℝ) : EReal) (c + δ) := by
  sorry

/-- **Theorem 1.2**, in the form of an integral: `∫ y / H(y) dy` between `μ(t)` and `μ(s)` is at
least `(t - s) / c`. -/
theorem IsSuperlevelAdmissible.le_integral (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) {s t : ℝ} (hs : τ < s) (hst : s < t)
    (ht : 0 < superlevelVolume I u U t)
    (hV : superlevelVolume I u U s ∈ massInterval (riemannianVolume I M univ)) :
    (t - s) / c ≤ ∫ y in (superlevelVolume I u U t)..(superlevelVolume I u U s), y / h y := by
  sorry

/-- **Theorem 1.2**, on an open set and above a level: the solution of (1.3) on `[t₁, t₂]` with
`g(t₂) = μ(t₂)` exists, and `g ≤ μ`. If `M` is compact, its dimension must be at least `2`: on a
circle the solution reaches the value `|M|` in finite time and stops. -/
theorem IsSuperlevelAdmissible.exists_isODESolution (hiso : IsoperimetricInequality I M h)
    (hc : 0 < c) (hdim : CompactSpace M → 2 ≤ finrank ℝ E)
    (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ < t₂)
    (h2 : ∃ x ∈ U, t₂ < u x) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume I u U t₂ ∧ IsODESolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume I u U t := by
  sorry

/-- **Theorem 1.2**, comparison with any solution, in any dimension: if `g` solves (1.3) on
`[t₁, t₂]` and `g(t₂) ≤ μ(t₂)`, then `g(t₁) ≤ μ(t₁)`. -/
theorem IsSuperlevelAdmissible.isODESolution_le (hiso : IsoperimetricInequality I M h)
    (hc : 0 < c) (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ < t₂)
    {g : ℝ → ℝ} (hg : IsODESolution h c g (Icc t₁ t₂))
    (hgV : ∀ t ∈ Icc t₁ t₂, g t ∈ massInterval (riemannianVolume I M univ))
    (h2 : g t₂ ≤ superlevelVolume I u U t₂) : g t₁ ≤ superlevelVolume I u U t₁ := by
  sorry

/-- **Theorem 1.1 and Remark 2.1**: `μ' ≤ -H(μ) / (c μ)` almost everywhere on `(τ, t₀)`, for every
function of class `C²`, Morse or not. The hypothesis that `u` is a Morse function is needed only for
the absolute continuity, `IsSuperlevelAdmissible.absolutelyContinuousOnInterval`. -/
theorem IsSuperlevelAdmissible.ae_deriv_le (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) :
    ∀ᵐ t : ℝ, τ < t → (∃ x ∈ U, t < u x) → ∃ d, HasDerivAt (superlevelVolume I u U) d t ∧
      d ≤ -(h (superlevelVolume I u U t) / (c * superlevelVolume I u U t)) := by
  sorry

end Monotonicity
