/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Main
public import Monotonicity.Isoperimetric.Sphere
public import Monotonicity.Applications.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic

/-!
# The space `𝒫ⱼ` on the sphere

The action of `SU(2)` on `𝒫ⱼ`, and Theorem 1.2 on the sphere for the
function `log (|f(z)| / (1 + |z|²)^(j/2))`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- The function `u = log (|f(z)| / (1 + |z|²)^(j/2))`. -/
noncomputable def blochLog (j : ℕ) (f : Polynomial ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f.eval z‖ - (j : ℝ) / 2 * Real.log (1 + ‖z‖ ^ 2)

/-- The spherical measure has total mass `1`. -/
instance isProbabilityMeasure_sphericalMeasure : IsProbabilityMeasure sphericalMeasure := by
  sorry

/-- The operator `T f(z) = (βz + conj α)^j f((αz - conj β) / (βz + conj α))` on `𝒫ⱼ`. -/
noncomputable def blochShift (j : ℕ) (α β : ℂ) (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (j + 1), Polynomial.C (f.coeff k) *
    (Polynomial.C α * Polynomial.X - Polynomial.C (starRingEnd ℂ β)) ^ k *
      (Polynomial.C β * Polynomial.X + Polynomial.C (starRingEnd ℂ α)) ^ (j - k)

/-- The Möbius transformation `z ↦ (αz - conj β) / (βz + conj α)` preserves the spherical
measure. -/
theorem measurePreserving_blochMoebius {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    MeasurePreserving (fun z : ℂ ↦ (α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α))
      sphericalMeasure sphericalMeasure := by
  sorry

/-- `|T f|`, with the weight, is `|f|`, with the weight, at the image point. -/
theorem blochDensity_blochShift {j : ℕ} {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (p : ℝ)
    {f : Polynomial ℂ} (hf : f.natDegree ≤ j) {z : ℂ} (hz : β * z + starRingEnd ℂ α ≠ 0) :
    blochDensity j p (blochShift j α β f) z =
      blochDensity j p f ((α * z - starRingEnd ℂ β) / (β * z + starRingEnd ℂ α)) := by
  sorry

/-- **Theorem 1.2 on the sphere**: the distribution function of `log (|f| / (1 + |z|²)^(j/2))`
crosses `1 - exp(2t/j)` at most once. -/
theorem singleCrossing_blochLog {j : ℕ} (hj : j ≠ 0) {f : Polynomial ℂ} (hf : f.natDegree ≤ j)
    (hf0 : f ≠ 0) :
    SingleCrossing sphericalMeasure (blochLog j f) (fun t ↦ 1 - Real.exp (2 * t / j)) 0 := by
  sorry

end Monotonicity
