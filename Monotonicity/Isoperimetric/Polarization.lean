/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs

/-!
# The isoperimetric inequality by polarization

Two-point symmetrization in a metric space with enough reflections: among the compact sets of given
measure, the balls have the smallest `ε`-neighbourhoods. The sphere, the plane and the hyperbolic
plane have these reflections.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {m : Measure X}

/-- `σ` is a reflection of `X` that preserves the measure `m`, and `s` is a function that is
positive on one side of its mirror and negative on the other. Two points on the same side are nearer
to each other than to their mirror images. -/
structure IsReflection (m : Measure X) (σ : X → X) (s : X → ℝ) : Prop where
  isometry : Isometry σ
  involutive : Function.Involutive σ
  measurePreserving : MeasurePreserving σ m m
  continuous : Continuous s
  apply_reflection : ∀ x, s (σ x) = -s x
  dist_le : ∀ x y, 0 ≤ s x → 0 ≤ s y → dist x y ≤ dist x (σ y)

/-- The polarization (two-point symmetrization) of a set. -/
def polarization (σ : X → X) (s : X → ℝ) (A : Set X) : Set X :=
  (A ∩ σ ⁻¹' A) ∪ ({x | 0 ≤ s x} ∩ (A ∪ σ ⁻¹' A))

/-- Polarization preserves the measure. -/
theorem IsReflection.measure_polarization {σ : X → X} {s : X → ℝ} (h : IsReflection m σ s)
    {A : Set X} (hA : MeasurableSet A) : m (polarization σ s A) = m A := by
  sorry

/-- The `ε`-neighbourhood of the polarization is contained in the polarization of the
`ε`-neighbourhood. -/
theorem IsReflection.thickening_polarization_subset {σ : X → X} {s : X → ℝ}
    (h : IsReflection m σ s) (A : Set X) (ε : ℝ) :
    Metric.thickening ε (polarization σ s A) ⊆ polarization σ s (Metric.thickening ε A) := by
  sorry

/-- **The isoperimetric inequality for neighbourhoods.** In a proper space where any two points are
exchanged by a reflection, the `ε`-neighbourhood of a compact set `A` has at least the measure of
the `ε`-neighbourhood of a ball of measure at most `m A`. -/
theorem measure_thickening_ball_le [ProperSpace X] [IsUnifLocDoublingMeasure m]
    [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (hrefl : ∀ x y : X, x ≠ y → ∃ σ s, IsReflection m σ s ∧ σ x = y ∧ 0 < s x) {A : Set X}
    (hA : IsCompact A) (o : X) {r : ℝ} (hr : m (Metric.ball o r) ≤ m A) {ε : ℝ} (hε : 0 < ε) :
    m (Metric.thickening ε (Metric.ball o r)) ≤ m (Metric.thickening ε A) := by
  sorry

end Monotonicity
