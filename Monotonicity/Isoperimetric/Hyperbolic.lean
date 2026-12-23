/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Isoperimetric.Model
public import Monotonicity.Isoperimetric.HyperbolicArea

/-!
# The isoperimetric inequality of the hyperbolic plane

The curvature is `-1`; the paper divides the area by `4π`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- **The isoperimetric inequality of the hyperbolic plane**: `|∂A|² ≥ 4π |A| + |A|²`. -/
theorem isoperimetricInequality_upperHalfPlane :
    IsoperimetricInequality 𝓘(ℝ, ℂ) UpperHalfPlane fun x ↦ 4 * Real.pi * x + x ^ 2 := by
  sorry

end Monotonicity
