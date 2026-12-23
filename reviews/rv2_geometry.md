# Referee 2: geometry (`B_geometry.md`; `Defs` first section, `Geometry/*`, `Distribution`, `Main`)

Read against the PDF (Sections 1, 2, 3, Theorem 5.1, Appendix, Remarks 1.4, 2.1). Lean checks with `scripts/lbuild --file` (Mathlib and Tau Ceti of the project). "Checked" = compiled by me.

## Verdict per module
| Module | Statements | Written proof |
|---|---|---|
| `Defs` (manifold section) | correct, faithful; no change needed | – |
| `Geometry/Hausdorff` | correct | **B1 cites the wrong lemmas (F2)**; volume identity has a much shorter proof (F4) |
| `Geometry/Coarea` | correct | complete up to F6, F7 |
| `Geometry/Morse` | correct | complete up to F6, F8 |
| `Geometry/SmallBalls` | correct | complete; name the lemma for the sphere (F9) |
| `Distribution` | correct; **`ae_deriv_le` has an unused hypothesis (F1)** | **one missing lemma in `exists_isMorseC2On_near` (F3)**; F5 |
| `Main` | correct, faithful (F10, F11 are remarks) | complete |

No blocker: I found no false statement, and no inconsistent or vacuous hypothesis. Majors: F1, F2, F3.

## Findings

**F1. `IsSuperlevelAdmissible.ae_deriv_le` — major (statement; decide before the freeze).** `hm : IsMorseC2On I u U` is not used by the proof of B5, and the statement is true without it.
`μ` is antitone on `(τ,∞)`, so differentiable a.e. there; at such a `t` with `μ(t)<|M|`, `le_integral` (which has no Morse hypothesis) gives `(t-s)/c ≤ ∫_{μ(t)}^{μ(s)} y/h` for `s↑t`, so `1/c ≤ (μ/h(μ))(-μ')`; if `μ(t)=|M|`, `μ' ≤ 0 = h`. The guide for implementers says to stop on an unused hypothesis, so this would come back.
*Fix*: delete `(hm : IsMorseC2On I u U)` from `ae_deriv_le`; docstring: "for every function of class `C²` (Morse or not) `μ' ≤ -H(μ)/(cμ)` a.e. on `(τ,t₀)`; the Morse hypothesis of Theorem 1.1 is needed only for the absolute continuity". Keep `hmorse` in `theorem1_1` (used for the first conjunct). In B5 delete the sentence "if the linter says it is unused here, report it".
This is also worth a NOTEBOOK line: (1.2) holds a.e. without the Morse hypothesis. The other uses of `IsMorseC2On` (`countable`, `absolutelyContinuousOnInterval`, `ae_deriv_le_of_contMDiffOn`) are real.

**F2. B1, `exists_frozenChart`, gradient bounds — major (proof).** `eventually_norm_symmL_trivializationAt_lt` and `eventually_norm_trivializationAt_lt` give only `∃ C > 0, ∀ᶠ y, ‖…‖ < C` (checked). They cannot give the constant `r`.
*Fix*: cite the lemmas of the same Mathlib file (`Topology/VectorBundle/Riemannian`) with constant `r > 1`: `eventually_norm_symmL_trivializationAt_self_comp_lt` (`‖symmL_p ∘ (triv_p)_y‖ < r` near `p`) and `eventually_norm_symmL_trivializationAt_comp_self_lt` (`‖(symmL_p)_y ∘ (triv_p)_p‖ < r`).
With `φ = ι ∘ symmL_p ∘ extChartAt I p`, `ι` the isometry to `EuclideanSpace`, the differential of `extChartAt I p` at `y` is the trivialization at `y`, so `dφ_y = ι ∘ (first map)` and `(dφ_y)⁻¹ = (second map) ∘ ι⁻¹`. These are the lemmas that `MetricBridge` itself uses.

**F3. B5, `exists_isMorseC2On_near`, `|Δw-Δu|<δ/2` — major (proof, completeness).** The document says that the Laplacian depends continuously on the 2-jet and cites `Laplacian/Chart`. That file has one theorem, `laplaceBeltrami_eq_sum_chartInvGramMatrix_hessian`; it does not express the Hessian by derivatives in the chart, and no file of Tau Ceti joins `laplaceBeltrami` with the weak Whitney topology (searched).
*Fix*: write this lemma in B5 (helper, not frozen): *for `L` compact and `ε>0`, `{g ∈ C²(M) : ∀ x∈L, |g x|<ε ∧ |Δg x|<ε}` is a neighbourhood of 0 in the weak Whitney `C²` topology.* Proof: cover `L` by finitely many `φ_α⁻¹(K)`, `K` compact in the target of the chart `α`.
There `Δg = Σ g^{ij} Hess g(V_i,V_j)`, `V_i = chartLocalFrame α i`, and `hessian_apply_eq_mvfderiv_sub` gives `Hess g(V_i,V_j) = V_i(V_j g) - dg(∇_{V_i}V_j) = D²(g∘φ_α⁻¹)(e_i,e_j) - D(g∘φ_α⁻¹)(coordinates of ∇_{V_i}V_j)`.
The functions `g^{ij}` and the coordinates of `∇_{V_i}V_j` are continuous (`contMDiffOn_chartLocalFrame`, `CovariantDerivative.contMDiffOn_leviCivitaConnection`), so bounded on `φ_α⁻¹(K)`: `|Δg| ≤ C_K · chartCkSeminorm α K 2 g`; conclude with `continuous_chartDerivativeSeminorm`. Apply it to `g = w - ũ` with `laplaceBeltrami_sub`.
Write also the two steps of the approximation: `ContMDiffMap.dense_setOf_contMDiff` with `N=2` gives `w₁` smooth near `ũ`; then `ContMDiffMap.exists_isMorseOn_union_hasCompactSupport_sub` with `K=L`, `A=∅`, in the `C^∞` topology, and `ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney` (`C^∞ → C²` is continuous) gives `w`. (`dense_setOf_isMorseOn` starts from a smooth function; it is not enough alone.)

**F4. B1, `riemannianVolume_eq_euclideanHausdorffMeasure` — minor (shorter proof, checked).** No density estimate and no limit `r→1` are needed. With a frozen chart `φ` (`r=2`) and `f=φ.symm`, Tau Ceti has the same left side in two change-of-variables theorems: `OrthonormalBasis.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict_of_injOn` (right side `μHE[n].restrict (f '' s)`) and
`Module.Basis.map_withDensity_riemannianJacobian_of_injOn` (right side `vol.restrict (f '' s)`). So the two measures agree on each `φ.source`, and `Measure.ext_of_biUnion_eq_univ` with a countable cover ends the proof. A complete proof from `exists_frozenChart` (20 lines, compiles) is in `scratch/rv2_vol.lean`.
*Fix*: replace the text of B1 by this argument. It is a preliminary fact, not an argument of the paper.

**F5. B5, `ae_deriv_le`: "`μ` is antitone (`Monotone.ae_differentiableAt`)" — minor.** `superlevelVolume` is a `toReal`; for `t ≤ τ` the volume can be infinite and the value is then 0, so `μ` is antitone only on `{t | τ < t}` (example: `U=M=ℝ²`, `u` with limit `τ` at infinity).
*Fix*: "`AntitoneOn μ {t | τ<t}` (checked: finite measure of compact sets), an open order-connected set; apply `MonotoneOn.ae_differentiableWithinAt_of_mem` to `-μ`, and `DifferentiableWithinAt.differentiableAt`". There is no `AntitoneOn` version in Mathlib. The same remark for "`μ` is left-continuous" in B3(1).

**F6. B3, weights in the coarea formula — minor.** The formula asks `hf : Measurable f` on all of `M`, but `u` and `|∇u|` are arbitrary outside `U`. `f = 1_{s≤u<t}/|∇u|`, `f=ψ(u)|∇u|`, `f=|∇u|` are not measurable as written.
*Fix*: write them as indicators: `f = (U ∖ crit).indicator (…)`, measurable because the function is continuous on that open set. (Do not weaken `hf` to `AEMeasurable`: the null set would then have to be handled on the level sets.)

**F7. `Coarea.lean`, `SmallBalls.lean`: removable instances — minor.** `[Nontrivial E]` in `lintegral_mul_enorm_mgradient_eq` and `aemeasurable_lintegral_level`: if `E` is trivial, `hcrit` forces `U=∅` (checked). `[Nonempty M]` in `exists_le_mul_sub`: if `M` is empty the interval is empty (checked). Both are used by the natural proof, so no linter complains, and all users have them.
*Fix*: optional; drop them and add one `rcases` line, or keep. Also B2 must import `Coarea.Integral` and `Coarea.Measurability` (both compiled), not only `Coarea.Basic`; the measurability statement is `MeasureTheory.aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt`. The image bounds are `LipschitzOnWith.euclideanHausdorffMeasure_image_le` (already for `μHE[d]`).

**F8. B3(1), from `∫ψD ≤ K∫ψ` to `D ≤ K` a.e. — minor.** One line is missing: `D` is a.e.-measurable (`aemeasurable_lintegral_level`) with values in `[0,∞]`; take `ψ ↑ 1_{(p,q)}` smooth (monotone convergence) to get `∫_p^q D ≤ K(q-p)` for all `r₀<p<q`, so `D` is locally integrable and `D ≤ K` at its Lebesgue points.

**F9. B4 — minor.** Name `euclideanHausdorffMeasure_sphere` (`TauCeti/Geometry/Euclidean/Volume/Sphere`, compiled): `μHE[n-1](sphere c r) = n·|B₁|·r^{n-1}`. The rest of B4 is right (`2n-2 ≥ n` needs `n ≥ 2`; the frontier of `A_ρ` is smooth with the sign given).

**F10. `theorem1_3`, `theorem5_1`, `hμV : ∀ t < t₀, μ₀ t ∈ massInterval |M|` — minor (documentation).** The paper asks only `μ₀ > 0`; since `H` lives on `(0,|M|]`, the literal reading is `0 < μ₀ ≤ |M|`. Nothing is lost for `n ≥ 2`:
(a) `M` compact: by `exists_le_mul_sub` a solution with limit 0 at `t₀` cannot reach `|M|` in finite time; (b) `M` not compact, `|M|<∞`: `μ<|M|` always, and if `μ₀=|M|` for `t ≤ t*`, then `le_integral` gives `μ<μ₀` everywhere, against the two normalizations, so there is no such `u`. Only a circle with a special `H` is excluded.
*Fix*: say this in B6 and in the docstring of `theorem1_3`.

**F11. NOTEBOOK entries — minor.** The case of the circle is in the docstrings and in `STATE.md`, not in B. Add to B5, with the counterexample: `M` the unit circle, `L=2π`, `H=4` on `(0,L)`, `H(L)=0`, `u=cos`, `c=1`: `g²(t)=g(t₂)²+8(t₂-t)/c` reaches `L` at a finite time with slope `≠0`, and there is no `C¹` continuation, so `D(t₁,t₂,μ(t₂))` does not exist for `t₁` very negative.
For `n ≥ 2` the sentence of the Appendix "this prevents blow up" also needs an argument on a compact `M` (the equation is singular at `g=|M|`); this is B4.

**F12. B5, simplification — minor.** In `exists_isMorseC2On_near` the conditions "`Δu ≥ -(c+δ/2)` and `u>τ` on `L`" are not needed: if `x∈W` and `w(x)>a+δ`, then `u(x)>a>τ`, so `Δu(x) ≥ -c` and `Δw(x) ≥ -c-δ`. It is enough that `K ⊂ W ⊂ W̄ ⊂ L ⊂ U`.

## Points checked, no objection
- **`IsoperimetricInequality`.** Says (1.1): `toReal` is harmless (compact closure gives finite volume, and `toReal ∈ massInterval` excludes the junk value 0). The hypothesis `0<|A|<|M|` removes only trivial or meaningless cases: `|A|=0` means `A=∅` (`H(0)` is not defined in the paper), `|A|=|M|<∞` follows from `eq_zero` (checked). `|M|=∞`: the interval is `(0,∞)` and `eq_zero` is void.
  Not vacuous: `ℝ²` (`4πx`), the sphere, `ℍ` (proved in C), `ℝ` and the circle (`H ≤ 4`), `(0,1)`. If `M` is disconnected with a compact component of volume `<|M|`, or a finite union of such, it is contradictory (checked), as in the paper: `∂A=∅` and `H>0`. Disconnected `M` with noncompact components is fine.
- **`HasSmoothBoundary`.** `A` is on one side of its boundary, the usual meaning. `M ∖ {p}` on a circle, or two arcs with a common end point, are excluded: this makes the hypothesis (1.1) weaker and the theorems stronger. Clopen sets have it (checked). It holds for `{u>r}`, `r` not a critical value; there `∂A ⊂ {u=r}` is enough.
- **`hypersurfaceMeasure`.** Well defined: the topology of `EMetricSpace.ofRiemannianMetric` is the given one by definition, so `BorelSpace` fits. `μHE[d]` is `μH[d]` with the factor that makes it Lebesgue measure on `ℝ^d`; on a `C¹` hypersurface it is the Riemannian area (distance in `M` and in the hypersurface agree to first order). `n=1`: points have measure 1 (checked). `n=0` would give `n-1=0`, excluded by `[Nontrivial E]`, which is needed: for one point `μ` has a jump.
- **`τ : EReal`, `a`, `b`.** Mathlib's `AbsolutelyContinuousOnInterval f a b` is on `uIcc a b`, symmetric in `a,b`; `τ<a` and `τ<b` put `uIcc a b` in `(τ,∞)`. Beyond `t₀` the value is 0 and the statement stays true. `τ=⊥` gives Theorem 1.1, a real `τ` gives Remark 2.1, `τ=⊤` is void.
- **`u` only `C²` on `U`.** `mfderiv`, `mgradient`, `laplaceBeltrami` depend on the germ (`laplaceBeltrami_congr_of_eventuallyEq`), are used only at points of the open set `U`, and `{x∈U : t ≤ u}` is compact, so closed in `M`: no boundary effect. `IsManifoldNondegenerateCriticalPoint` contains `ContDiffAt ℝ 2`, so `countable_setOf_mfderiv_eq_zero` is true with no regularity hypothesis on `u`. Sign convention `Δ = div ∘ grad`.
- **Remark 1.4.** (1.1) is asked on `M`, not on `U={u>-∞}`; this is what the proof needs, and avoids the condition `H(|U|)=0`. `hU` in `theorem5_1` is reasonable (automatic for `U=M`).
- **B5.** The estimate `μ(r+δ) ≤ μ_w(r) ≤ μ(r-δ)`, the range of `μ_w` on `[s',t']`, and both cases of `exists_isODESolution` are right. If `μ(t₁)=|M|`, `{u≥t₁}` is compact with open null complement, so `M` is compact and `hdim` applies.
- **Tau Ceti names.** All those of the document exist and are compiled: `exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn` (as claimed), `VolumeDensity/{AreaFormula, Chart/Hausdorff}`, `exists_ball_subset_target_chartVolumeDensity_mem_Icc` (it is in `VolumeDensity/Measure`), `lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber`, `volume_preimage_inter_setOf_fderiv_ne_zero` (namespace `MeasureTheory`),
  `integral_mul_laplaceBeltrami` (`f∈C¹` with compact support, `g∈C²` global: the cut-off of B3 is needed and is described), `ContMDiffMap.dense_setOf_contMDiff` (in `ContMDiffMap/Chart/Smoothing`), `ContMDiffMap.exists_isMorseOn_union_hasCompactSupport_sub`. Positivity on open sets and local finiteness of `riemannianVolume` are instances (checked). `Coarea/Critical` and `Coarea/DistributionFunction` are not compiled; they are not needed.

## Claimed errors of the paper (checked in the PDF)
1. **Sard (p. 5).** Right: Sard for real functions on an `n`-manifold needs `Cⁿ`; `u` is only `C²`, so the citation fails for `n ≥ 3` (Whitney). The conclusion is true, since the critical points of a Morse function are isolated. A wrong justification, not a wrong result.
2. **`C²` level sets (p. 5).** Right: "`∂A_t` is a smooth submanifold" is only `C²`, and (1.1) is assumed for smooth boundaries. A gap; the repair by approximation is correct and is a good reason to change the order 1.1 → 1.2 of the paper.
3. **The circle in Theorem 1.2.** Right, see F11: "the solution `D(t,t₂,μ(t₂))` exists for every `t<t₂`" is false for `n=1`, `M` compact. `isODESolution_le` holds in every dimension.
4. **Linear `G` and `|Ω|=|M|` in Theorem 5.1 (p. 14).** Right: for `G(x)=x`, `Ω=M` both sides are 1 for every `u`, while the paper says that non-linearity is not needed. The four cases of `theorem5_1` are correct.
