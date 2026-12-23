# B. Riemannian geometry (`Geometry/*`, `Distribution`, `Main`)

`n = finrank ℝ E`, `vol = riemannianVolume I M`, `ℋ = hypersurfaceMeasure I M = μHE[n-1]`, distance: Riemannian. Depends on `Defs`, A1–A3, Tau Ceti.

## B1. `Geometry/Hausdorff.lean`
- **exists_frozenChart.** `TauCeti.Manifold.exists_open_lipschitzOnWith_extChartAt_tangentSpace_and_leftInvOn` (MetricBridge) gives near `p` the map `c(y) = symmL_p (extChartAt I p y) ∈ T_pM` and a left inverse, both `r`-Lipschitz.
  Compose `chartAt`, the homeomorphism of `I` (boundaryless), the continuous linear equivalence `symmL` and a linear isometry `T_pM ≃ₗᵢ EuclideanSpace ℝ (Fin n)` (`stdOrthonormalBasis`), and restrict to a neighbourhood: `OpenPartialHomeomorph`, `C^∞` in both directions.
  Gradient bounds: `|∇u(x)| = ‖du_x‖` (Tau Ceti `Gradient/Basic`), `d(u∘φ⁻¹) = du∘dφ⁻¹`, and `‖dφ_x‖, ‖dφ⁻¹‖ ≤ r` on a smaller neighbourhood (Mathlib `Topology/VectorBundle/Riemannian`: `eventually_norm_symmL_trivializationAt_self_comp_lt` for `dφ_y`, `eventually_norm_symmL_trivializationAt_comp_self_lt` for its inverse; the differential of `extChartAt I p` at `y` is the trivialization at `y`).
- **riemannianVolume_eq_euclideanHausdorffMeasure.** Written proof (compiles, from `exists_frozenChart`): `/data/lean/papers-lean/MR4929479/scratch/rv2_vol.lean`, by comparing two change-of-variables theorems of Tau Ceti (`VolumeDensity/ChangeOfVariables`). Alternative: for `r>1` every point has an open neighbourhood `W` with `r^{-k}μHE[n](B) ≤ vol(B) ≤ r^k μHE[n](B)` for Borel `B⊂W`, `k=k(n)`: the Hausdorff side by the `r`-Lipschitz charts (`LipschitzOnWith.hausdorffMeasure_image_le`, or
  `VolumeDensity/Chart/Hausdorff`), the volume side by the continuity of the chart density (`VolumeDensity/AreaFormula`, `exists_ball_subset_target_chartVolumeDensity_mem_Icc`). `μHE[n]=volume` on `EuclideanSpace ℝ (Fin n)`. Countable cover by such `W`, disjoint Borel pieces: the inequality for all Borel `B⊂M`. Let `r→1`.

## B2. `Geometry/Coarea.lean`
Euclidean input: `TauCeti…Coarea.Integral.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber` with `F=ℝ` (`normDet` of the adjoint is the norm of `fderiv`; see `volume_preimage_inter_setOf_fderiv_ne_zero` in the same file for this step).
Fix `r>1`; cover `U` by countably many frozen charts with source in `U`, take disjoint Borel pieces `B_i`. On `B=B_i`, `v=u∘φ⁻¹`, `F=f∘φ⁻¹`:
`∫_B f|∇u|dvol ≤ r^{n+1}∫_{φB}F|∇v| = r^{n+1}∫_t∫_{φB∩{v=t}}F dμHE[n-1] ≤ r^{2n}∫_t∫_{B∩{u=t}}f dℋ dt`, and the reverse inequality with the same constants (change of variables under a bi-Lipschitz map for `vol = μHE[n]` and for `μHE[n-1]`). Sum over `i`, `r→1`.
**aemeasurable_lintegral_level.** `J_r(t)=Σ_i∫_{φ_iB_i∩{v_i=t}}F_i dμHE[n-1]` is a.e.-measurable (Euclidean coarea: `MeasureTheory.aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt`, `Coarea.Measurability`) and `r^{-n}J_r ≤ J ≤ r^nJ_r` for the function `J` of the statement. So `J = lim J_{r_k}` for `r_k→1`. Images: `LipschitzOnWith.euclideanHausdorffMeasure_image_le`. If `E` is trivial, `hcrit` forces `U=∅`: treat this case first. (Prove this lemma first; the coarea formula uses `lintegral_const_mul` for it.)

## B3. `Geometry/Morse.lean` (paper: Section 2)
- **countable.** A nondegenerate critical point is isolated in the critical set (Tau Ceti `Analysis/Calculus/Morse/Basic`, read in a chart), so the critical set in `U` is discrete, and countable (second countable). So its volume is 0 (`n ≥ 1`) and its image under `u` is countable. NOTEBOOK: Sard's theorem, quoted in the paper, needs `u ∈ Cⁿ`.
- **absolutelyContinuousOnInterval.** `K={x∈U: a∧b ≤ u}` compact, finite volume. Coarea on `U∖crit` with `f=1_{s≤u<t}/|∇u|` (always write the weights as indicators of the open set `U∖crit`: `u` is arbitrary outside `U`, and `f` must be measurable on `M`): `μ(s)-μ(t)=∫_s^t J`, `J(r)=∫_{U∩{u=r}∖crit}|∇u|⁻¹dℋ`, integrable on `[a∧b,a∨b]`. The integral of an integrable function is absolutely continuous.
  So `μ' = -J` a.e.
- **ae_deriv_le_of_contMDiffOn.** `P(r)=ℋ(U∩{u=r})`, `D(r)=∫_{U∩{u=r}}|∇u|dℋ`.
  (1) *Green*: `D(r) ≤ cμ(r)` for a.e. `r>τ`. Let `r₀>τ`, `ψ ≥ 0` smooth with compact support in `(r₀,∞)`, `φ(s)=∫_{-∞}^sψ`. `φ(u)` (0 outside `U`) is `C²` with compact support in `{u ≥ r₀'}`, `r₀'>r₀`. Multiply `u` by a smooth cutoff equal to 1 near that set to get a global `C²` function. Tau Ceti `integral_mul_laplaceBeltrami`:
  `∫φ'(u)|∇u|² = -∫φ(u)Δu ≤ c∫φ(u) ≤ c‖ψ‖₁μ(r₀)`. By coarea the left side is `∫ψD`. So `∫ψD ≤ cμ(r₀)∫ψ` for all such `ψ`, so `D ≤ cμ(r₀)` a.e. on `(r₀,∞)` (`D` is a.e.-measurable by B2; `ψ↑1_{(p,q)}` gives `∫_p^qD ≤ cμ(r₀)(q-p)`, so `D` is locally integrable; Lebesgue points). For all rational-dense `r₀<r`, `r₀↑r`: `μ` is left-continuous.
  (The paper uses the Gauss–Green formula on `{u ≥ t}`; testing with `φ(u)` and the coarea formula gives it for a.e. `t` without a trace theorem.)
  (2) `r` not a critical value (all but countably many): `A={x∈U: r<u}` is open, its closure is in the compact set `{u ≥ r}`, `∂A={x∈U: u=r}` and `ρ=r-u` shows `HasSmoothBoundary`; `vol{u=r}=0` for all but countably many `r`. So `vol A=μ(r)`.
  (3) If `μ(r)∈(0,|M|)`: (1.1) and Cauchy–Schwarz (`ENNReal.lintegral_mul_le_Lp_mul_Lq`): `h(μ) ≤ P² ≤ D·J ≤ cμ·J = -cμμ'`. If `μ(r)=|M|<∞`, `h=0` and `μ' ≤ 0`. `μ(r)>0` because `{u>r}` is open and not empty.

## B4. `Geometry/SmallBalls.lean`
Fix `p∈M`, a chart; for small `ρ`, `B_ρ`= preimage of the closed Euclidean ball of radius `ρ`. `A_ρ=M∖B_ρ` is open, `∂A_ρ` = the sphere, smooth (`ρ²-|x-x₀|²` as defining function, with the sign that is negative on `A_ρ`), `ℋ(∂A_ρ) ≤ Cρ^{n-1}` (Lipschitz chart; `euclideanHausdorffMeasure_sphere`, Tau Ceti `Geometry/Euclidean/Volume/Sphere`), `cρⁿ ≤ vol B_ρ ≤ Cρⁿ`, `ρ↦vol B_ρ` continuous.
So each `x` close to `|M|`, `x<|M|`, is `|M|-vol B_ρ`, and `h(x) ≤ C²ρ^{2n-2} ≤ C²ρⁿ ≤ C'(|M|-x)` as `2n-2 ≥ n`, `ρ ≤ 1`.

## B5. `Distribution.lean` (paper: Appendix)
- **exists_isMorseC2On_near.** `K={x∈U: a ≤ u}`, compact. Choose `K⊂W⊂W̄⊂L⊂U`, `W` open, `L` compact, ; where `w>a+δ` on `W`, `u>a>τ`, so `Δu ≥ -c` there. `ũ=χu` global `C²`, `=u` near `L`. Tau Ceti `Morse/Generic/Basic` (weak Whitney `C²` topology; the smooth functions that are Morse on `L` are dense, or first `dense_setOf_contMDiff`, then `exists_isMorseOn_union_hasCompactSupport_sub`)
  gives `w` smooth, Morse on `W`, with `|w-u|<δ` and `|Δw-Δu|<δ/2` on `L` (lemma L below). For `t>a+δ`, `{x∈W: w ≥ t}={x∈L: w ≥ t}` (as `w ≥ t ⇒ u>a ⇒ x∈K⊂W`), closed in `L`: compact.
  *The two steps*: `ContMDiffMap.dense_setOf_contMDiff` (`N=2`) gives `w₁` smooth near `ũ`; then `exists_isMorseOn_union_hasCompactSupport_sub` with `K=L`, `A=∅` in the `C^∞` topology and `ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney` give `w`.
  *Lemma L*: for `L` compact and `ε>0`, `{g∈C²(M): ∀x∈L, |g x|<ε ∧ |Δg x|<ε}` is a neighbourhood of 0 in the weak Whitney `C²` topology. Proof: cover `L` by finitely many `φ_α⁻¹(K)`. There `Δg=Σg^{ij}Hess g(V_i,V_j)` (`Laplacian/Chart`: `laplaceBeltrami_eq_sum_chartInvGramMatrix_hessian`, `V_i=chartLocalFrame α i`) and by `hessian_apply_eq_mvfderiv_sub`
  `Hess g(V_i,V_j)=D²(g∘φ_α⁻¹)(e_i,e_j)-D(g∘φ_α⁻¹)(coordinates of ∇_{V_i}V_j)`; the coefficients are continuous (`contMDiffOn_chartLocalFrame`, `CovariantDerivative.contMDiffOn_leviCivitaConnection`), so `|Δg| ≤ C·chartCkSeminorm α K 2 g`; conclude with `continuous_chartDerivativeSeminorm`. Apply to `g=w-ũ` (`laplaceBeltrami_sub`). An alternative that avoids the connection: the divergence form of `Δ` in a chart, proved in `../MR2956935/BeurlingLandau/Manifold/Chart.lean` (may be vendored with attribution).
- **le_integral.** Take `a` with `τ<a<s`, `δ` small with `a+δ<s+δ<t-δ`. With `w`: `μ(r+δ) ≤ μ_w(r) ≤ μ(r-δ)` for `r>a+δ`. Let `s'=s+δ`, `t'=t-δ`; on `[s',t']` `μ_w` has values in `[μ(t),μ(s)]⊂(0,|M|)`. `Φ(x)=∫_{μ(t)}^x y/h`: `Φ∘μ_w` is absolutely continuous with derivative `≤ -1/(c+δ)` a.e. (B3), so
  `(t-s-2δ)/(c+δ) ≤ ∫_{μ_w(t')}^{μ_w(s')} y/h ≤ ∫_{μ(t)}^{μ(s)} y/h`. Let `δ→0`.
- **exists_isODESolution.** `μ(t₁) ≥ μ(t₂)>0`. (i) `μ(t₁)<|M|`: A1 with `b=μ(t₁)`; `g(r) ≤ μ(r)` since `∫_{μ(t₂)}^{g(r)}=(t₂-r)/c ≤ ∫_{μ(t₂)}^{μ(r)}`. (ii) `μ(t₁)=|M|`: `{u ≥ t₁}` is compact with null open complement, so `M` is compact and `n ≥ 2`. If `μ(t₂)=|M|`, `g` is constant (`h(|M|)=0`).
  Otherwise B4 gives `∫_{μ(t₂)}^b y/h→∞` as `b→|M|`; take `b<|M|` large; compare as in (i) where `μ(r)<|M|`, trivially elsewhere.
- **isODESolution_le.** `μ(t₁) ≥ μ(t₂) ≥ g(t₂)>0`. If `μ(t₁)=|M|` clear. Otherwise `∫_{g(t₂)}^{g(t₁)}=(t₂-t₁)/c ≤ ∫_{μ(t₂)}^{μ(t₁)} ≤ ∫_{g(t₂)}^{μ(t₁)}`.
- **ae_deriv_le** (`C²`, Morse or not). `μ` is antitone on `(τ,∞)` only (`toReal` of an infinite volume is 0), so use `MonotoneOn.ae_differentiableWithinAt_of_mem` for `-μ` on `(τ,∞)`. At such `t` with `μ(t)<|M|`, divide `(t-s)/c ≤ ∫_{μ(t)}^{μ(s)}y/h` by `t-s` and let `s↑t`: `1/c ≤ (μ/h(μ))(-μ')`. If `μ(t)=|M|`, `μ' ≤ 0=h`.
  NOTEBOOK: the level sets of a `C²` function are only `C²`, and (1.1) is for smooth boundaries, so 1.1 for `C²` functions is deduced from 1.2 (proved by approximation).

## B6. `Main.lean`
- **singleCrossing.** `m=vol.restrict U`; `m{t ≤ u}=vol{x∈U: t ≤ u}<∞`. `le_of_le`: `isODESolution_le` on `[s,t]` (restriction of the solution on `(-∞,t₀)`). `lt_of_lt`: the same with `ν(t)<μ(t)`, strict in the last inequality of the proof (or `μ(s)=|M|>ν(s)`).
- **theorem1_1, 1_2**: `U=univ`, `τ=⊥`. **theorem1_3**: `IsNormalizedProfile`: continuity of `μ₀` from the equation; then A2; `u ≤ t₀` on `U`: `{x∈U: u>t₀}` is open and null, so empty (`vol` is positive on open sets).
- **theorem5_1**: `m=vol.restrict U`, `vol Uᶜ=0`, so `m=vol`; `StrictAntiOn`, `BijOn` from A1; A3.

## Implementation notes
- B1 follows the frozen charts as written; the volume identity is the change-of-variables proof of review F4.
  The gradient bounds use the two sharp chart lemmas of Tau Ceti `Gradient/Basic`.
- B2: the constants are `r^{n-1}` for the level integrals and `r^{n+1}` for the solid ones (`r^{2n}` in total),
  and both changes of variables come from one inequality for a Lipschitz map (`setLIntegral_le_mul_comp`).
- B5, lemma L (`Geometry/LaplacianContinuity.lean`): the alternative route was taken. The Laplacian is read in a chart as `Σ g^{ij}∂_i∂_jF + Σ b_j∂_jF` with `b` continuous (copied from `MR2956935`, `BeurlingLandau/Manifold/Chart.lean`); the Levi-Civita connection is not used.
- B5, `exists_isMorseC2On_near`: `W` is the interior of `L`; the approximation is asked to be `δ`-close (not `δ/2`), and `Δu ≥ -c` is used only where `w > a+δ` (finding F12).
- B5, `exists_isODESolution`, `μ(t₁)=|M|`: `b` is explicit, from `∫ x₀/(C(V-y)) dy = x₀/C · log((V-x₀)/(V-b))`.
## Implementation notes (B3, B4; `Geometry/Morse.lean`, `Geometry/SmallBalls.lean`)
- B3(1): the bound `∫_[p,q] D ≤ cμ(r₀)(q-p)` uses `ContDiffBump`s that are `1` on `[p,q]`; `D ≤ cμ(r₀)` a.e. follows by differentiating `x ↦ ∫_a^x D`. Instead of left continuity of `μ`, the passage
  `r₀ ↑ r` uses the continuity of `μ` at the points where `μ' = -J`.
- B3(2): `vol A = μ(r)` follows from the continuity of `μ` at `r`, without discussing the levels of positive volume.
- B4: the chart is a frozen chart with factor `2`; the metric estimates are stated for an arbitrary `EMetricSpace`.
