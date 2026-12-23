/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Isoperimetric.Model

/-!
# The isoperimetric inequality of the plane
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The isoperimetric inequality of the plane**: `|∂A|² ≥ 4π |A|`. -/
theorem isoperimetricInequality_complex :
    IsoperimetricInequality 𝓘(ℝ, ℂ) ℂ fun x ↦ 4 * Real.pi * x := by
  sorry

end Monotonicity
