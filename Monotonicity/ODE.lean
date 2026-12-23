/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs

/-!
# The differential equation (1.3)

The equation `g' = -h(g) / (c g)` is separable: `∫ y / h(y) dy` between two values of a solution is
the time between them, divided by `c`. This gives existence, uniqueness, comparison and the
continuous dependence on the data.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {h : ℝ → ℝ} {c : ℝ} {V : ℝ≥0∞}

/-- The integral `∫ y / h(y) dy` between two values of a solution of (1.3) is the time between them,
divided by `c`. -/
theorem IsODESolution.integral_eq (hc : 0 < c) (hh : ContDiffOn ℝ 1 h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : IsODESolution h c g S) (hgV : ∀ t ∈ S, g t ∈ massInterval V) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) : ∫ y in (g t)..(g s), y / h y = (t - s) / c := by
  sorry

/-- A solution of (1.3) is strictly decreasing. -/
theorem IsODESolution.strictAntiOn (hc : 0 < c) (hh : ContDiffOn ℝ 1 h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : IsODESolution h c g S) (hgV : ∀ t ∈ S, g t ∈ massInterval V) : StrictAntiOn g S := by
  sorry

/-- **Uniqueness** of the solution of (1.3) with a given value at one point. -/
theorem IsODESolution.eqOn (hc : 0 < c) (hh : ContDiffOn ℝ 1 h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g₁ g₂ : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg₁ : IsODESolution h c g₁ S) (hg₂ : IsODESolution h c g₂ S)
    (hV₁ : ∀ t ∈ S, g₁ t ∈ massInterval V) (hV₂ : ∀ t ∈ S, g₂ t ∈ massInterval V) {t : ℝ}
    (ht : t ∈ S) (h12 : g₁ t = g₂ t) : EqOn g₁ g₂ S := by
  sorry

/-- **Existence** of the solution of the backward problem (1.3) on `[s, t]` with `g(t) = a`, if the
values up to some `b < V` are enough for the time `t - s`. -/
theorem exists_isODESolution (hc : 0 < c) (hh : ContDiffOn ℝ 1 h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a b s t : ℝ} (ha : a ∈ massInterval V)
    (hb : b ∈ massInterval V) (hab : a ≤ b) (hst : s ≤ t)
    (htime : (t - s) / c ≤ ∫ y in a..b, y / h y) :
    ∃ g : ℝ → ℝ, g t = a ∧ IsODESolution h c g (Icc s t) ∧
      ∀ r ∈ Icc s t, a ≤ g r ∧ g r ≤ b := by
  sorry

/-- A solution of (1.3) on `(-∞, t₀)` with limit `0` at `t₀` takes all the values of `(0, V)`. -/
theorem IsODESolution.surjOn (hc : 0 < c) (hh : ContDiffOn ℝ 1 h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : IsODESolution h c g (Iio t₀)) (hgV : ∀ t < t₀, g t ∈ massInterval V)
    (h0 : Tendsto g (𝓝[<] t₀) (𝓝 0)) : SurjOn g (Iio t₀) (massInterval V) := by
  sorry

end Monotonicity
