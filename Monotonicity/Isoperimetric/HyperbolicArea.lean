/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Isometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# The area of the hyperbolic plane in the disc

The area of the upper half-plane is `4π` times the hyperbolic measure of the disc, and the
hyperbolic disc of radius `r` has area `2π (cosh r - 1)`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- The hyperbolic measure of the disc is the image of the area of the upper half-plane, divided by
`4π`, under the Cayley transform. -/
theorem map_riemannianVolume_upperHalfPlane_eq :
    (riemannianVolume 𝓘(ℝ, ℂ) UpperHalfPlane).map
        (UpperHalfPlane.discCoordinate UpperHalfPlane.I) =
      ENNReal.ofReal (4 * Real.pi) • discMeasure := by
  sorry

/-- **The area of a hyperbolic disc** of radius `r` is `2π (cosh r - 1)`. -/
theorem riemannianVolume_upperHalfPlane_ball (o : UpperHalfPlane) {r : ℝ} (hr : 0 ≤ r) :
    riemannianVolume 𝓘(ℝ, ℂ) UpperHalfPlane (Metric.ball o r) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)) := by
  sorry

end Monotonicity
