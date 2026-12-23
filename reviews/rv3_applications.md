# Referee 3: isoperimetric inequalities and applications (documents C, D)

Reviewed: `Defs` (three geometries), `Isoperimetric/*`, `Applications/{Rigidity,BlochModel,Bloch,Glauber,SU11Model,SU11}`; `Exponential` read for the interface only.
Read against the PDF, pages 9–16 (pages 10–13, 15, 16 as images).

## Verdicts
| Module | Statement | Written proof |
|---|---|---|
| `Defs` (measures, densities, states) | accept | – |
| `Minkowski` | accept | accept (wording, m1) |
| `Polarization` | accept | accept |
| `Model` | accept | accept |
| `Plane`, `SphereArea`, `Sphere` | accept | accept |
| `HyperbolicArea`, `Hyperbolic` | accept | accept (pointers, m2) |
| `Rigidity` | accept | accept; a much shorter proof exists (m3) |
| `BlochModel` | accept | accept |
| `Bloch` | accept | accept after m4, m5 |
| `Glauber` | **change `theorem4_2` (M1)** | accept |
| `SU11Model` | accept | **repair the Laplacian step (M2)** |
| `SU11` | accept | accept |

No blocker. No false statement found. Two majors.

## Major
**M1. `theorem4_2`: `hGc` is stronger than the paper where the paper is right.** Theorem 4.2 is printed for a convex `G`, without continuity (and the text after it says "for a general convex function `G`").
The blueprint is right that *uniqueness* fails: `G=0` on `[0,1)`, `G(1)=1` is convex and not linear, and the functional is `0` for every normalized `f`, because `m{d=1}=0` (`SingleCrossing.measure_eq_zero`).
But the *inequality* holds for every convex `G` with `G 0 = 0`, and the Lean statement assumes continuity for both parts.
Proof without continuity: `G` is continuous on `(0,1)`, and the limits `G(0+) ≤ 0`, `G(1-) ≤ G(1)` exist.
- If `G(0+)<0`: `d>0` a.e. and `d→0` at infinity, so `G(d) ≤ G(0+)/2` on a set of infinite measure, and the positive part is integrable. Both sides are `⊥`.
- If `G(0+)=0`: replace `G(1)` by `G(1-)`. This changes `G∘d` only on the null set `{d=1}`, for `f` and for the state. Then use the continuous case.

*Fix*: delete `hGc` from the hypotheses, keep the first conjunct as it is, and make the second one
`ContinuousWithinAt G (Icc 0 1) 1 → ¬ IsLinearOn G 1 → ∀ a : ℂ, …`
(continuity at `0` is not needed there: `≠ ⊥` excludes `G(0+)<0`). `theorem4_1`, `theorem4_3`, `5_2`–`5_4` have "continuous" in the paper; leave them.

**M2. `singleCrossing_discLog`, blueprint D5: the step `Δ_ℍ = y²Δ_e` is not covered by the reference.** `Laplacian/Chart` gives only `Δu = Σ g^{ij} Hess u(∂ᵢ,∂ⱼ)` with the *Riemannian* Hessian, so the Christoffel terms of `ℍ` are still to be computed.
*Fix*: use `ContMDiffRiemannianMetric.laplaceBeltrami_rescale` (Tau Ceti `Geometry/Manifold/Riemannian/Hessian/Conformal.lean`) with `g = poincareRiemannianMetric`, factor `f = y²`. In dimension 2 the gradient term has the factor `n-2=0`, so `Δ_flat u = y⁻²Δ_ℍ u`.
The flat metric makes `(↑) : ℍ → ℂ` a local Riemannian isometry: `IsLocalRiemannianIsometry.laplaceBeltrami_comp` (`Hessian/Isometry`) and `laplaceBeltrami_eq_laplacian`. (The `euclideanMetric` of `UpperHalfPlane/Riemannian/Basic` is `private`; this direction avoids it.)
`Hessian/Conformal` has no `.olean` in the shared store: it must be compiled first, like the others in `scratch/tc_modules.txt`.
The same remark applies to the "Alternative" of D2. The main route of D2 (`laplaceBeltrami_comp_coe_sphere_of_smul`, `μ=0`) is correct; keep only that one.

## Minor
**m1. C1, step 1.** "it is a negative multiple of the last coordinate vector or a positive one" is confusing. Write: after a rotation the gradient of `ρ∘φ⁻¹` at `φ(p)` is a *positive* multiple of `eₙ`, so `{ρ<0}={z<g(y)}`. It is nonzero by the gradient bound in `exists_frozenChart`.

**m2. C6, names.** `UpperHalfPlane.riemannianVolume_eq_volume` is already in Tau Ceti; so is the invariance of `volume` under `GL(2,ℝ)` (`UpperHalfPlane/PSL/Action`). `z↦1/z̄` is the action of a matrix of determinant `-1`, so `glToIsom` gives the isometry and the invariance of the measure together.

**m3. `eq_const_of_lintegral_le`: a shorter proof.** With `A=|f(0)|^{p/2}`, the first lemma for the exponent `p/2` gives `A ≤ ∫|f|^{p/2}ρ`. So `∫(|f|^{p/2}-A)²ρ = ∫|f|^pρ - 2A∫|f|^{p/2}ρ + A² ≤ A²-2A²+A² = 0`.
So `|f|=|f(0)|` a.e., then everywhere by continuity, and `f` is constant by the maximum modulus principle. No Jensen formula, no strict convexity, no separate case `f(0)=0`. The written proof is also correct.

**m4. A missing common lemma.** `theorem4_1` and `theorem5_2` both need: *norm 1 and `m{u ≥ t}=ν(t)` for all `t<0` ⇒ `f` is a coherent state*; the same for 4.2/5.3 and 4.3/5.4. State it once per model, for example
`exists_eq_blochState (hj) (hp) (hf) (hnorm) (h : ∀ t < 0, sphericalMeasure.real {z | t ≤ blochLog j f z} = 1 - Real.exp (2 * t / j)) : ∃ α β, ‖α‖^2 + ‖β‖^2 = 1 ∧ f = blochState j α β`.

**m5. `norm_div_le_blochNorm`, `j=0`.** The statement allows `j=0` (true: `f` is constant), but D3 uses A4, which needs `j ≠ 0`. Add the case `j=0` to the proof.

**m6. The states are never shown to be admissible.** "The maximum is attained at" also needs `(blochState j α β).natDegree ≤ j`, `Differentiable ℂ (glauberState α a)` and `DifferentiableOn ℂ (discState α p a) (ball 0 1)`. Add these three short lemmas; the proofs use them anyway.

**m7. Hypotheses that are not needed.** `hε` in `measure_thickening_ball_le` (for `ε ≤ 0` both sides are `0`); `hα` in `isCompact_setOf_le_discDensity` (the local estimate holds for every real `α`). Drop them, or keep them on purpose.

**m8. `measurePreserving_discInvolution`.** The toolkit has it for `hyperbolicArea` (`Disc/Area.lean`). Add the bridge `discMeasure = ENNReal.ofReal π⁻¹ • hyperbolicArea` to D5.

**m9. `hj : j ≠ 0`.** D should give the reason: for `j=0` the normalized functions are the constants of modulus 1, `blochState 0 α β = 1`, and uniqueness fails. The phase can be absorbed only for `j ≥ 1`.

## Claimed errors of the paper
All real, checked on the page images:
- **(4.5), Theorem 5.3: `pα/π`** should be `pα/(2π)`: `∫e^{-pα|z|²/2}=2π/(pα)`, so the coherent states would have norm `2`. The proof on page 12 has `F=pα/(2π)e^{pt}`. More precisely: the first display of 4.2 (page 11) has the weight `e^{-α|z|²}`, for which `pα/π` is right; the weight was changed to `e^{-α|z|²/2}` and the constant was not.
- **4.2 without continuity**: uniqueness fails, the inequality does not (M1). Correct the NOTEBOOK line in D4.
- **4.3**: `Δ_𝔻=π(1+|z|²)²Δ_e` should be `π(1-|z|²)²Δ_e`; the value `-4πα/p` is right for the latter.
- **5.4**: `∫_𝔻` should be `∫_Ω`, `Ω⊂ℂ` should be `Ω⊂𝔻`, `(1+|z|²)^{α/p}` should be `(1-|z|²)^{α/p}`.
- **5.2–5.4, linear `G`, `Ω` of full measure**: equality for every `f`; the "only if" is false.

Not in the blueprint; add to the notebook (the Lean statements are already right):
- **(4.2)**: "for `1 ≤ p ≤ q`, equality iff …" is false for `p=q`. Lean has `p<q`.
- **(4.2)**: "multiple of the reproducing kernel" misses `f=c z^j`: it gives equality and is not a multiple of any `K_j(·,w)`, `w∈ℂ` (it is `w=∞`). Lean uses `blochState`, which contains it.
- **5.2**: the superlevel set "is a disk in `ℂ`" is false in general: it is a spherical cap. For `f=z^j` it is the exterior of a disc; it can also be a half-plane. In 5.3 and 5.4 the remark is right; Lean omits it in all three.

## What was checked
**By hand.**
- *Polarization*: every case of the inclusion; `σx=x` on `{s=0}`; `𝒞` closed and stable; `Ψ` upper semicontinuous and strictly increasing; `s o ≥ 0`; density points (Mathlib's theorem is for closed balls, which is enough). The axioms of `IsReflection` in the three models, with `s∘σ=-s` and `0<s x`.
- *Minkowski*: finite cover, null boundaries of the pieces, `|P_i|`, the power of `1+η`, `n=1`. `Model`: finite volume, `q→ℋ(∂A)`.
- *Constants*: `v'²=h(v)` in the three models; the three solutions `ν`; `c = j/2, 2α, α/p`; `K∫pe^{pt}ν=1`; `q(ν(t))=e^{pt}`; the factor `4π` in both `map_…` theorems.
- *Junk values*: `log 0` and the poles of the Möbius maps are on null sets; outside the disc `discMeasure=0`; non-integrable `f` gives Bochner integral `0`, so it is not normalized; `f=0` is not normalized; `0^p=0` as `p>0`; `f=0` in `blochNorm_le_blochNorm` is `c=0`; `R=0` in `Rigidity` contradicts `hone`; `ofReal (a)⁻¹` has the same value for both readings.
- *Uniqueness*: for `j ≥ 1`, `w(βz+ᾱ)^j=(w₁βz+w₁ᾱ)^j` with `w₁^j=w`, `|w₁|=1`, so no unimodular factor is needed for Bloch states. It is needed, and present, in the other two.
- *Equality cases*: `0<m Ω<m univ` (also for linear `G`), full measure with `G` not linear (`t=0` gives `Ω` = everything), full measure with `G` linear.

**Numerically** (python, equal-area grids; errors at the level of the discretization, at most `3·10⁻⁴`).
- 60 random `(j,p,f)` on the sphere, `j ≤ 6`: Theorem 4.1 for six functions `G`, (4.1), (4.2), one crossing, 5.2 for superlevel sets and random `Ω`. No violation.
- 25 random polynomials in the plane and 25 in the disc: `d ≤ 1`, 4.2 and 4.3 for `x²` (and `x log x` in the plane), one crossing, 5.3 and 5.4 for `G(x)=x` and superlevel sets. No violation.
- Norms and distribution functions of the states, Wehrl value `j/(j+1)`, `blochShift` and its top coefficient, the `discState` identity and involution, the four Laplacians, `dist_le` in `ℍ`, the polarization inclusion for random finite sets in `ℍ`.

**In Lean** (`scripts/lbuild --file`): `‖glauberState α a z‖·exp(-α‖z‖²/2)=exp(-α‖z-a‖²/2)` with the casts of `Defs`; `ProperSpace` and `SecondCountableTopology` for `ℍ`.
**Library names**: the main Mathlib, Tau Ceti and toolkit names quoted in C and D exist; the exception in content is M2.
