/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic

/-!
# The area of the sphere in stereographic coordinates

The area of the unit sphere is `4π` times the spherical measure of the plane, and the spherical cap
of radius `r` has area `2π (1 - cos r)`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- The spherical measure is the image of the area of the unit sphere, divided by `4π`, under a
stereographic projection `x ↦ (x₀ + i x₁) / (1 - x₂)`. -/
theorem map_riemannianVolume_sphere_eq :
    (riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).map
        (fun x ↦ ((x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I) / (1 - (x.val 2 : ℂ))) =
      ENNReal.ofReal (4 * Real.pi) • sphericalMeasure := by
  sorry

/-- **The area of a spherical cap** of angular radius `r` is `2π (1 - cos r)`. -/
theorem riemannianVolume_sphere_cap (o : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {r : ℝ}
    (hr : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    riemannianVolume (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        {x | InnerProductGeometry.angle (o : EuclideanSpace ℝ (Fin 3)) x < r} =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r)) := by
  sorry

end Monotonicity
