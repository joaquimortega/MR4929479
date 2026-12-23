/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Isoperimetric.Model
public import Monotonicity.Isoperimetric.SphereArea

/-!
# Lévy's isoperimetric inequality of the sphere

The sphere has radius `1` and area `4π`; the paper normalizes the area to `1`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- **Lévy's isoperimetric inequality of the unit sphere**: `|∂A|² ≥ 4π |A| - |A|²`. -/
theorem isoperimetricInequality_sphere :
    IsoperimetricInequality (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      fun x ↦ 4 * Real.pi * x - x ^ 2 := by
  sorry

end Monotonicity
