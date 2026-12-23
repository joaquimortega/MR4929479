# D. The three families of coherent states (`Applications/*`)

`d` denotes the density (`blochDensity`, `glauberDensity`, `discDensity`), `u` its logarithm divided by `p` (`blochLog`, …): `d=e^{pu}` outside the zeros of `f`, a null set. At a zero the Lean value of `u` is junk; it does not matter for measures.

## D1. `Rigidity.lean`
Polar coordinates (toolkit `AnalysisToolkit.Complex.Polar`: `lintegral_eq_lintegral_circleMap`) and `|f(0)|^p ≤` average of `|f|^p` on the circle of radius `r` (toolkit `norm_rpow_le_circleAverage`). Multiply by `ρ(r)`, integrate, `∫ρ=1`.
`ρ` may be negative somewhere in the first lemma: `ofReal(|f|^pρ)=|f|^p ofReal ρ` still holds.
*Rigidity* (**use this proof**): with `A=|f(0)|^{p/2}`, the first lemma for the exponent `p/2` gives `A ≤ ∫|f|^{p/2}ρ`, so `∫(|f|^{p/2}-A)²ρ = ∫|f|^pρ-2A∫|f|^{p/2}ρ+A² ≤ 0`. So `|f|=|f(0)|` a.e., everywhere by continuity, and `f` is constant (maximum modulus).
Longer alternative: equality ⇒ for a.e. `r<R`, `|f(0)|^p=avg_r|f|^p`. (If `f(0)=0`, then `f=0` a.e., so everywhere.) If `f(0)≠0`: `log|f(0)| ≤ avg_r log|f| ≤ (1/p)log avg_r|f|^p` (Jensen's formula and Jensen's inequality) with equality; strict convexity of `exp` ⇒ `|f|^p` is constant on the circle `|z|=r`, for a.e. `r`, equal to `|f(0)|^p`. So `|f|=|f(0)|` on `|z|<R` by continuity, and `f` is constant (open mapping / maximum modulus). NOTEBOOK: the paper says "for large enough r".

## D2. `BlochModel.lean`
- `isProbabilityMeasure`: `∫_0^∞2r(1+r²)^{-2}dr=1`.
- `blochDensity_blochShift`: `blochShift f(z)=(βz+ᾱ)^jf(φ(z))` where `φ(z)=(αz-β̄)/(βz+ᾱ)`, and `(1+|φ(z)|²)|βz+ᾱ|²=1+|z|²`.
- `measurePreserving_blochMoebius`: change of variables off the point `z=-ᾱ/β`; `φ'=1/(βz+ᾱ)²`; injective; image = `ℂ` minus a point; the identity above.
- **singleCrossing_blochLog.** *Reduction to `deg f<j`.* If `deg f=j ≥ 1`, `f` has a root `a`; take `α,β` with `α/β=a`, `|α|²+|β|²=1`. The coefficient of `z^j` in `blochShift f` is `Σc_kα^kβ^{j-k}=β^jf(a)=0`. By the last two items `blochLog` of the shift has the same distribution function (a.e. defined maps), so the claim for the shift gives the claim for `f`.
  *`deg f<j`.* `S=` unit sphere, `N=e₂`, `z(x)` as in C5, `U=S∖({N}∪{f(z(x))=0})`, open. `ũ=u∘z=log|f(z(x))|+(j/2)log((1-x₂)/2)`, smooth on `U`. `ũ→-∞` at `N` (since `|f(z)| ≤ C(1+|z|²)^{(j-1)/2}`) and at the zeros, so `{x∈U: ũ ≥ t}` is closed in `S`, compact.
  *Laplacian*: `Δ_Sũ=-j/2` on `U`. `log(|x|-x₂)` is harmonic on `ℝ³` minus the ray, and `Δlog|x|=1/|x|²`; so the 0-homogeneous function `log(1-x₂/|x|)` has Laplacian `-1/|x|²` and `Δ_Slog(1-x₂)=-1` (`laplaceBeltrami_comp_coe_sphere_of_smul` with `μ=0`). `log|f(z(x))|` with `z(x)=(x₀+ix₁)/(|x|-x₂)`, 0-homogeneous: `z` satisfies `Δz=0`, `Σ(∂_iz)²=0`, so `Δ(g∘z)=0` for `g` harmonic (locally `log|f|=Re` of a holomorphic function).
  *Apply* `IsSuperlevelAdmissible.singleCrossing` with `h=4πx-x²`, `c=j/2`, `ν̃(t)=4π(1-e^{2t/j})`, a solution: `-h(ν̃)/(cν̃)=-(2/j)(4π-ν̃)=-(8π/j)e^{2t/j}=ν̃'`, with values in `(0,4π)`. Then `SingleCrossing.transfer` with `k=4π` and C5.

## D3. `Bloch.lean`
`K=pj/2+1`, `ν(t)=1-e^{2t/j}`, `IsNormalizedProfile`: `K∫_{-∞}^0pe^{pt}(1-e^{2t/j})dt=K(1-p/(p+2/j))=1`. For `u₀=blochLog j 1`: `m{u₀ ≥ t}=m{|z|² ≤ e^{-2t/j}-1}=1-e^{2t/j}`. `blochState j α β=blochShift j α β 1`, so all coherent states have the same distribution and norm 1. `blochNorm=1` ⟺ `K∫d=1` ⟹ `f≠0`, and `hnorm` of A4.
- `hj`: for `j=0` the phase cannot be absorbed (`blochState 0 α β=1`) and uniqueness fails.
- `norm_div_le_blochNorm`: `f=0` trivial; `j=0`: `f` is constant, both sides are `|f|`; scale to norm 1; `d ≤ 1` a.e. (A4), so everywhere (continuity, `m` positive on open sets).
- **theorem4_1**: A4; `G∘d` is bounded and measurable, `m` finite, so `extIntegral` = Bochner integral (`extIntegral_eq_integral`).
  *Uniqueness* is `exists_eq_blochState` (used also in 5.2): `m{u ≥ t}=ν(t)>0` for `t<0`, so `sup d=1`. By the reduction of D2 we may assume `deg f<j` (shift; coherent states go to coherent states: `blochShift` is a group action, inverse `(ᾱ,-β)`), so `d→0` at infinity and `d(z₀)=1` for some `z₀∈ℂ`. Shift with `-β̄/ᾱ=z₀`: `d(0)=1`, i.e. `|f̃(0)|=1`. D1 with `R=∞`, `ρ(r)=K(π(1+r²)^{2+pj/2})⁻¹`, `∫ρ=1`: `f̃` constant, `=w`, `|w|=1`. So `f=w(βz+ᾱ)^j`, and `w=w₁^j` is absorbed: `f=blochState j (α w̄₁) (β w₁)`.
- **blochNorm_le_blochNorm**: `f=0` trivial (`c=0`). Scale to `‖f‖_p=1`. `G(x)=x^{q/p}`, convex, not linear. `∫d_q=∫G(d_p) ≤ ∫G(d_p^{(1)})=1/(qj/2+1)`. So `‖f‖_q ≤ 1`, equality iff coherent state.
- **wehrl**: `G(x)=x log x` (0 at 0), convex, continuous, not linear, `p=2`. Value for `f=1`: `∫_0^1s^jlog(s^j)ds=-j/(j+1)²` (distribution of `(1+|z|²)⁻¹` is uniform on `(0,1)`).
- **theorem5_2**: A4 with `q(s)=(1-s)^{pj/2}`, `q(ν(t))=e^{pt}`. `BijOn` onto `(0,1)`. The set is `{d ≥ q(m Ω)}`. For the converse, "`∃t, Ω=ᵐ{d ≥ t}`" ⇒ `m Ω=m{d ≥ t}`, so `{d ≥ t}={d ≥ q(m Ω)}` a.e. for a coherent state. If `m Ω=1`: `Ω=ᵐuniv={d ≥ 0}`.

## D4. `Glauber.lean`
`K=pα/(2π)`, `ν(t)=-2πt/α`, `K∫pe^{pt}(-2πt/α)dt=1`; `q(s)=e^{-pαs/(2π)}`, `V=∞`.
- `tendsto_glauberDensity`: `d(z) ≤ C∫_{ball z 1}d` (toolkit `Weights/Subharmonic`: `ofReal_norm_rpow_mul_exp_le_setLIntegral_ball`, or `|f(w)e^{-αz̄w…}|^p` subharmonic) and the tail of an integrable function tends to 0.
- **singleCrossing**: `M=ℂ`, `U={f≠0}`, `Δu=-2α` (`log|f|` harmonic, `Δ|z|²=4`), superlevel sets compact by the previous item and `u→-∞` at the zeros; `h=4πx`, `c=2α`, `ν'=-2π/α=-4π/(2α)`. `U` has full measure.
- `isGlauberNormalized_glauberState`: `|state_a(z)|e^{-α|z|²/2}=e^{-α|z-a|²/2}`; translation; Gaussian integral.
- **theorem4_2, 5_3**: as in D3 with `T_af(z)=e^{αāz-α|a|²/2}f(z-a)`; the maximum of `d` is attained because `d→0`. D1 with `R=∞`, `ρ(r)=Ke^{-pαr²/2}`. In 5.3 with `volume Ω<∞`, `{d ≥ t}` has finite measure only for `t>0`.
  NOTEBOOK: (4.5) has `pα/π` instead of `pα/(2π)`; uniqueness needs `G` continuous at 1 (`G=0` on `[0,1)`, `G(1)=1`).
  *4.2 without continuity*: `G` is continuous on `(0,1)`; the limits `G(0+) ≤ 0`, `G(1-) ≤ G(1)` exist. If `G(0+)<0`: `d>0` a.e. and `d→0`, so `G(d) ≤ G(0+)/2` on a set of infinite measure and the positive part is integrable: both sides are `⊥`. If `G(0+)=0`: replace `G(1)` by `G(1-)`; this changes `G∘d` only on the null set `{d=1}`; then the continuous case. For uniqueness `≠⊥` excludes `G(0+)<0`.
  The uniqueness is `exists_eq_glauberState`.

## D5. `SU11Model.lean`, `SU11.lean`
`K=α-1`, `ν(t)=e^{-pt/α}-1`, `K∫pe^{pt}ν=(α-1)(α/(α-1)-1)=1`; `q(s)=(1+s)^{-α}`, `V=∞`.
- `measurePreserving_discInvolution`: `discMeasure = ofReal π⁻¹ • hyperbolicArea`, toolkit `Disc/Area.lean` (`discInvolution`, Möbius invariance of the measure `(1-|z|²)^{-2}dxdy`); outside the disc `discMeasure=0`.
- `discDensity_comp_mul_discState`: `1-|φ_a(z)|²=(1-|a|²)(1-|z|²)/|1-āz|²`, and `|discState a z|^p=(1-|a|²)^α/|1-āz|^{2α}` (`Complex.norm_cpow_of_ne_zero`, real exponent).
- `isCompact_setOf_le_discDensity`: at `z`, `d(z)=|f(φ_z(·))discState z|^p(0) ≤ C∫_{|w|<1/2}(…)(1-|w|²)^αdm=C∫_{φ_z(ball 0 1/2)}d dm`, and these sets leave every compact as `|z|→1`.
- **singleCrossing**: `M=ℍ`, `τ↦w=discCoordinate I τ`, `ũ=log|f(w(τ))|+(α/p)log(1-|w(τ)|²)`, `1-|w|²=4Im τ/|τ+i|²`. `Δ_ℍ=y²Δ_e`: `ContMDiffRiemannianMetric.laplaceBeltrami_rescale` (Tau Ceti `Riemannian/Hessian/Conformal`) with `g=poincareRiemannianMetric` and factor `y²`; the gradient term has the factor `n-2=0`; the rescaled metric makes `(↑):ℍ→ℂ` a local isometry (`IsLocalRiemannianIsometry.laplaceBeltrami_comp`, `laplaceBeltrami_eq_laplacian`). (`Laplacian/Chart` alone leaves Christoffel terms.) So `Δ_ℍũ=(α/p)y²Δlog y=-α/p`. `h=4πx+x²`, `c=α/p`, `ν̃=4πν`: `-h/(cν̃)=-(p/α)(4π+ν̃)=ν̃'`. Transfer with `k=4π` and C6. (Only `α>0` is needed; for `α ≤ 1` no `f≠0` is integrable.)
- **exists_eq_discState**, **theorem4_3, 5_4**: as in D3, D4 with `φ_a` (an involution, `f↦(f∘φ_a)·discState a` is an involution up to the constant 1). D1 with `R=1`, `ρ(r)=K(1-r²)^{α-2}/π`.
  NOTEBOOK: misprints of 4.3 (Laplacian `(1-|z|²)²`) and 5.4 (`∫_Ω`, `Ω⊂𝔻`, `(1-|z|²)^{α/p}`).

## Implementation notes
- **D2.** `singleCrossing_blochLog` applies `IsSuperlevelAdmissible.singleCrossing` to the `0`-homogeneous extension of `u∘z` restricted to the sphere. `Δ(log|f(z(x))|)=0` is computed directly along lines (`Δz=0`, `Σ(∂_iz)²=0`, with `f'/f` differentiated), without a local logarithm of `f`.
- **D3.** `hj` in `exists_eq_blochState`: for `j=0` the normalized functions are the constants of modulus `1`, `blochState 0 α β = 1`, and uniqueness fails; the phase can be absorbed only for `j ≥ 1`. `norm_div_le_blochNorm` treats `j=0` separately. The norm of the coherent states is computed from `∫(1+|z|²)^{-pj/2}dm`, and the Wehrl value from the integral of `(1+t)^{-(j+2)}log(1+t)`.

- D1: the rigidity proof is the short one. The integrals are lower integrals throughout.
- D4, `tendsto_glauberDensity`: the second option, with the entire function
  `w ↦ f(w) exp(-α z̄ w + α|z|²/2)` and the sub-mean value inequality on discs
  (`AnalysisToolkit.Complex.LocalEstimates`); no subharmonic weights.
- D4, 4.2 without continuity: `G` is replaced by the continuous convex function on `[0,1]` which
  equals `G` on `(0,1)` (values at both ends changed at once), when its value at `0` is `0`.
- D5: the bridge `discMeasure = π⁻¹ • hyperbolicArea` is `discMeasure_eq_smul_hyperbolicArea`, and
  `discMeasure univ = ⊤` (`discMeasure_univ`) comes from the areas of the pseudohyperbolic discs.
  `Δ_ℍ = y²Δ_e` as in the text, with the flat metric written as `poincareRiemannianMetric`
  rescaled by `y²`.
- D5: the distribution function of the coherent states is computed at `a = 0` (a disc) and moved by
  `φ_a`; the normalization at `a = 0` and `lintegral_weight` by polar coordinates.
