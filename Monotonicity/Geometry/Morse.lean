/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Geometry.Coarea
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# Theorem 1.1 for smooth Morse functions

The proof of Section 2 of the paper: the coarea formula, the Cauchy-Schwarz inequality on the level
sets, the Gauss-Green theorem and the isoperimetric inequality. The critical points of a Morse
function are isolated, so Sard's theorem is not needed.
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

/-- The critical points of a Morse function are a countable set. -/
theorem IsMorseC2On.countable_setOf_mfderiv_eq_zero (hu : IsMorseC2On I u U) :
    {x ∈ U | mfderiv I 𝓘(ℝ) u x = 0}.Countable := by
  sorry

/-- The distribution function of a Morse function is locally absolutely continuous. -/
theorem IsSuperlevelAdmissible.absolutelyContinuousOnInterval
    (hu : IsSuperlevelAdmissible I u U τ c) (hm : IsMorseC2On I u U) {a b : ℝ} (ha : τ < a)
    (hb : τ < b) :
    AbsolutelyContinuousOnInterval (superlevelVolume I u U) a b := by
  sorry

/-- **Theorem 1.1 for smooth functions**: `μ' ≤ -H(μ) / (c μ)` almost everywhere. -/
theorem IsSuperlevelAdmissible.ae_deriv_le_of_contMDiffOn
    (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) (hs : ContMDiffOn I 𝓘(ℝ) ∞ u U)
    (hm : IsMorseC2On I u U) :
    ∀ᵐ t : ℝ, τ < t → (∃ x ∈ U, t < u x) → ∃ d, HasDerivAt (superlevelVolume I u U) d t ∧
      d ≤ -(h (superlevelVolume I u U t) / (c * superlevelVolume I u U t)) := by
  sorry

end Monotonicity
