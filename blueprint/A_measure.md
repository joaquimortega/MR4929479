# A. ODE and measure theory (`ODE`, `Crossing`, `Rearrangement`, `Applications/Exponential`)

Notation: `V ∈ [0,∞]` total volume, `J = massInterval V = (0,V)` (open, order-connected), `μ(t) = m.real {u ≥ t}`, `b = F(t₀) > 0`
(`F` is strictly increasing with limit 0 at `-∞`). Depends on: `Defs`, Mathlib only.

## A1. `ODE.lean` (paper: Appendix, "standard comparison theorem"; here the equation is separable)
Put `w(y) = y / h y`, continuous and positive on `J`.
- **integral_eq.** For `s < t` in `S`, `[s,t] ⊆ S`. `Φ(x) = ∫_{g t}^x w` has derivative `w(x)` at each `x ∈ J` (FTC; the interval between two points of `J` is in `J`,
  `w` is continuous there). By the chain rule `Φ∘g` has derivative within `[s,t]` equal to `w(g)·(-h(g)/(c g)) = -1/c`, so `Φ(g(r)) = (t-r)/c`
  (a function with constant derivative within an interval is affine: `Convex.is_const_of_fderivWithin_eq_zero` or `constant_of_derivWithin_zero` applied to `Φ∘g + r/c`).
  `r = s` gives the claim. The case `s > t` by symmetry, `s = t` trivial.
- **strictAntiOn.** `s<t`: `∫_{g t}^{g s} w = (t-s)/c > 0`; if `g s ≤ g t` the integral is `≤ 0`.
- **eqOn.** `∫_{g₁ t}^{g₁ r} w = ∫_{g₂ t}^{g₂ r} w`, with `g₁ t = g₂ t`; so `∫_{g₁ r}^{g₂ r} w = 0` and `w>0` gives equality.
- **exists_isODESolution.** Choose `a' < a`, `b' > b` in `J` (open). `Φ(x) = ∫_a^x w` is strictly increasing with derivative `w>0` on `(a',b')`; it is a homeomorphism onto its image, which contains
  `[0, (t-s)/c]` since `Φ(b) ≥ (t-s)/c`. `g(r) = Φ⁻¹((t-r)/c)`; `HasDerivAt.of_local_left_inverse` (or `HasStrictDerivAt.to_localInverse`) gives `g' = -(1/c)/w(g) = -h(g)/(c g)`. Outside `[s,t]` the value of `g` is irrelevant. `a ≤ g ≤ b` by monotonicity.
- **surjOn.** Let `x ∈ J`. If `g s < x` for all `s<t₀`: fix `t₁<t₀`; for `s<t₁`, `g s ∈ [g t₁, x]` (antitone) and `(t₁-s)/c = ∫_{g t₁}^{g s} w ≤ ∫_{g t₁}^x w`, constant; false as `s → -∞`.
  So `g s ≥ x` for some `s`, and `g → 0` at `t₀⁻`, so IVT on `[s, t']` gives `x`.

## A2. `Crossing.lean` (paper: Section 3, Lemma 3.1 and proof of Theorem 1.3)
**Layer cake.** `F(y) = ∫_{-∞}^y F'` (`F ≥ 0`, limit 0), `F' = deriv F ≥ 0`. By Tonelli `∫⁻ F(u) dm = ∫⁻_ℝ F'(t) m{u ≥ t} dt`
(`m` need not be σ-finite: use that `{u ≥ t}` has finite measure for all `t`, so `u` restricted to `⋃_n {u ≥ -n} = X` is σ-finite; prove `SigmaFinite m` first from `lt_top`).
Same formula for any `K(t) = ∫_{-∞}^t k`, `k ≥ 0` measurable. `{F'>0}` is open, and dense because `F` is strictly increasing and `C¹`.
Facts: `μ` is antitone, left-continuous (continuity from above, finite measures); `ν` is continuous on `(-∞,t₀)`.
**Density principle (D).** If `P(t) = m{..}` antitone or left-continuous and `Q` continuous on an open interval `I`, and `P = Q` a.e. on `{F'>0} ∩ I`, then `P = Q` on `I`.
- **measure_eq_zero.** Suppose `m{u ≥ t₀} = δ > 0`. Then `μ(t) ≥ δ > ν(t)` for `t<t₀` near `t₀`, so by `lt_of_lt` `μ > ν` on `(-∞,t₀)`. `1 ≥ ∫_{t<t₀} F'μ ≥ ∫_{t<t₀} F'ν = 1`, so `F'(μ-ν)=0` a.e., so `F'=0` a.e. on `(-∞,t₀)`: contradiction with `∫F'ν = 1`.
- **exists_crossing.** So `∫_{t<t₀} F'μ = 1 = ∫_{t<t₀} F'ν` (both integrable). `T = {t<t₀ : ν t ≤ μ t}` is an initial segment of `(-∞,t₀)` by `le_of_le`.
  If `T` is everything, `F'(μ-ν) ≥ 0` has integral 0, so `μ=ν` a.e. on `{F'>0}`, so everywhere by (D): contradicts `hne`. If `T = ∅`, the same with the opposite sign. So `t₁ = sup T < t₀`, `t₁ ∈ T` by left-continuity of `μ` and continuity of `ν`; `μ<ν` on `(t₁,t₀)`.
  If `μ ≤ ν` on all of `(-∞,t₁]`, then `F'(ν-μ) ≥ 0` everywhere with integral 0 and `ν-μ>0` on `(t₁,t₀)`: contradiction. So `μ(t₂)>ν(t₂)` for some `t₂ ≤ t₁`, and `lt_of_lt` gives it for all `t<t₂`.
- **The function `G`.** `G` is convex, continuous on `[0,b]`, `G 0 = 0`. Let `g = deriv G` on `(0,b)`, monotone where it exists (a.e.; all points except countably many). Write `g⁺, g⁻`, `B(y)=∫_0^y g⁺`, `A(y)=∫_0^y g⁻`; both are finite, `G = B - A` on `[0,b]`
  (FTC on `[x,y] ⊂ (0,b)`, where `G` is Lipschitz, and limits). So `B∘F(u) = ∫_{-∞}^{u} g⁺(F)F'` and the same for `A` (change of variables, or: both sides are locally absolutely continuous).
  General lemma: if `f = β - α`, `α,β ≥ 0` measurable and `∫⁻β < ∞`, then `extIntegral m f = ∫⁻β - ∫⁻α`.
  **In Lean take `g(x) = derivWithin G (Ioi x) x`** (right derivative; `deriv G` is 0 at corners, so not monotone): `ConvexOn.monotoneOn_rightDeriv`, `ConvexOn.differentiableWithinAt_Ioi_of_mem_interior`, FTC `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`. `deriv G = g` a.e. on `(0,b)` by `ConvexOn.ae_differentiableAt_of_mem` (Tau Ceti `Analysis/Calculus/Rademacher`, compiled),
  and for a null set `N`, `∫⁻_{F⁻¹N}F' = |N| = 0` (`lintegral_image_eq_lintegral_abs_deriv_mul`), so `deriv G(F)F'ν = g(F)F'ν` a.e.
  *Finiteness of the positive parts* (`ν` is not assumed antitone): take `x₁∈(0,b)`, `s₁=F⁻¹(x₁)`. For `t<s₁`, `g⁺(F) ≤ g⁺(x₁)` and `∫F'ν=1`; on `[s₁,t₀)` `ν` is bounded (continuous, limit 0) and `∫g⁺(F)F' ≤ B(b)<∞`. The same for `μ`, with `μ ≤ μ(s₁)`. This replaces the next paragraph.
  (Old text) `∫⁻ B(F(u)) < ∞`: if `g<0` somewhere, let `x*>0` with `g⁺=0` on `(0,x*)`: then `B(F(u)) ≤ B(b) 1_{F(u) ≥ x*}` and `m{F(u) ≥ x*}<∞`. Otherwise `B = G ≤ (G(b)/b) x` by convexity and `∫F(u)=1`. The same bounds hold for `∫_{t<t₀} g⁺(F)F'ν`
  (it is the same layer-cake formula for the function `ν⁻¹` on `(0,V)`; or directly: on `{F ≥ x*}` `ν` is bounded by `ν(F⁻¹x*)` ; otherwise `∫g⁺(F)F'ν ≤` bounded part `+ g(x₁)∫F'ν`).
  So `extIntegral m (G∘F∘u) = ∫⁻g⁺(F)F'μ - ∫⁻g⁻(F)F'μ` over `t<t₀` and the right side of (1.6) is the same with `ν`. This proves **extIntegral_ne_top** and **extIntegral_eq_of_measure_eq** (from `heq`: `m{u ≥ t}<∞` for all `t`, `m{u ≥ t}=0` for `t ≥ t₀` as `ν → 0`, and `∫F(u)=∫F'ν=1`).
- **extIntegral_le.** If `∫⁻g⁻(F)F'μ = ∞` the left side is `-∞`. Otherwise, if `μ=ν` there is equality. Else take `t₁` as in Lemma 3.1 and `κ` with `g ≤ κ` on `(0,F(t₁))`, `g ≥ κ` on `(F(t₁),b)`.
  `∫_{t<t₀}g⁻(F)F'ν<∞`: for `t<t₁` `ν ≤ μ`, for `t>t₁` `g⁻(F) ≤ κ⁻`. Now everything is integrable and, since `∫F'(ν-μ)=0`,
  `RHS - LHS = ∫_{t<t₀} (g(F)-κ)F'(ν-μ) ≥ 0`: for `t<t₁` both factors `≤ 0`, for `t>t₁` both `≥ 0`. (This is the argument of the paper.)
- **eq_of_extIntegral_eq.** With finite values, equality gives `(g(F)-κ)F'(ν-μ)=0` a.e. If `μ≠ν`: `ν-μ>0` on `(t₁,t₀)`, so `g(F(t))=κ` for a.e. `t∈(t₁,t₀)∩{F'>0}`, a dense set; `g` monotone ⇒ `g=κ` on `(F(t₁),b)`. The same on `(0,F(t₂))`. Monotone ⇒ `g=κ` on `(0,b)`, `G(x)=κx` on `[0,b]`: linear, contradiction.

## A3. `Rearrangement.lean` (paper: Theorem 5.1)
Here `G>0` on `(0,b]`, so `g>0` on `(0,b)`, `G` is strictly increasing, `G(x) ≤ (G(b)/b)x`; `k(t) = g(F(t))F'(t) ≥ 0`, positive on a dense open set up to a null set. All integrals below are `≤ G(b)/b`.
- `∫⁻_Ω G(F(u)) dm = ∫⁻_{t<t₀} k(t) m(Ω∩{u ≥ t}) dt` (layer cake for `m.restrict Ω`), and `profileIntegral F G ν t₀ a = ∫⁻_{t<t₀} k(t) min(a, ν(t)) dt`:
  for `s∈(0,V)`, `ν⁻¹(s) ≥ t ⟺ s ≤ ν(t)`, so `|{s<a : ν⁻¹(s) ≥ t}| = min(a,ν t)`. This gives `profileIntegral_lt_top`.
- `m(Ω∩{u ≥ t}) ≤ min(a, μ(t))`, `a = m Ω`. So it is enough that `ϕ(a) := ∫k (min(a,ν) - min(a,μ)) ≥ 0`. (The function `ϕ` of the paper: `∫_0^aG(F(u*)) = ∫k min(a,μ)` by layer cake, and the two monotonicity steps are the same. `u*` is not in Mathlib in this form.)
  If `μ=ν`, zero. Otherwise let `t₁`, `t₂` be as in Lemma 3.1 and `a₁ = ν(t₁)`. **(i)** `a ≤ a₁`: for `t ≤ t₁` both minima are `a`; for `t>t₁` `μ<ν`, so the integrand is `≥ 0`.
  **(ii)** `a>a₁`: for `t>t₁` the minima are `ν, μ`; for `t ≤ t₁`, `min(a,ν)-min(a,μ) ≥ ν-μ`. So `ϕ(a) ≥ ∫k(ν-μ) ≥ 0` by Theorem 1.3.
- **Equality, `0<a<V`.** If `μ≠ν` then `ϕ(a)>0`: (i) for `t` near `t₀`, `μ(t)<ν(t)<a`, strictly positive integrand on an interval; (ii) `ϕ(a)-∫k(ν-μ) = ∫_{t<t₁}k[(μ-a)⁺-(ν-a)⁺] > 0` because `ν(t)>a` near `-∞` and `μ>ν` there.
  So `μ=ν`, and equality in the first step gives `m(Ω∩{u ≥ t}) = min(a,ν t)` for a.e. `t` in `{k>0}`, so for all `t` (left-continuity). At `t* = ν⁻¹(a)`: `m(Ω∩{u ≥ t*}) = a = m Ω = m{u ≥ t*}`, finite, so `Ω = {u ≥ t*}` a.e. Converse: direct.
- **Equality, `m Ω = V`, `G` not linear.** Equality ⇒ `∫kμ = ∫kν` and `m(Ω∩{u ≥ t})=μ(t)` for all `t<t₀`. The first and Theorem 1.3 give `μ=ν`; the second gives `{u ≥ t} ⊆ Ω` a.e. for all `t`, so `Ω = X` a.e.
- **`G` linear, `m Ω = V`.** `∫⁻_X G(F(u)) = κ = profileIntegral` always; equality iff `∫_{Ωᶜ}F(u)=0` iff `Ω = X` a.e. (`F>0`). NOTEBOOK: the paper misses this case.

## A4. `Applications/Exponential.lean`
`F(t) = K e^{pt}`, `t₀=0`, `F(0)=K`, `G̃(x) = G(x/K)` on `[0,K]`: convex, continuous, linear iff `G` is linear on `[0,1]`. `G̃(F(u)) = G(e^{pu})`.
- `transfer`: divide by `k`; `aemeasurable` is `hv`. `ae_exp_le_one`: `measure_eq_zero` ⇒ `u<0` a.e.
- `extIntegral_exp_le`, `eq_of_extIntegral_exp_eq`: Theorem 1.3 of A2 for `u`; `extIntegral_eq_of_measure_eq` for `u₀`.
- `setLIntegral_exp_le`: A3 with `invFunOn ν (Iio 0) s = t` for `s=ν t`, so `G̃(F(ν⁻¹s)) = G(q s)`; superlevel sets: `ν⁻¹(a) ≤ u ⟺ q(a)=e^{pν⁻¹(a)} ≤ e^{pu}`.

## Implementation notes (ODE, Crossing, Exponential)
- `exists_isODESolution`: the hypothesis `s ≤ t` was not used and has been removed.
- ODE `exists_isODESolution`: `Ψ = invFunOn Φ (Icc a' b')`; continuity from strict monotonicity and surjectivity onto a neighbourhood.
- `Crossing` begins with the layer-cake formula (`lintegral_setLIntegral_Iic_eq`, `setLIntegral_Iic_ofReal_of_hasDerivAt`, `lintegral_ofReal_comp_eq_of_hasDerivAt`, `sigmaFinite_of_measure_superlevel_lt_top`).
- `G = ∫_0 g`: `g - g(b/2)` has a sign on each side of `b/2`, which gives integrability of `g` on `(0,b)`; then FTC inside and continuity at the ends.
- `deriv G = g` a.e. on `(0,b)` follows from `IntervalIntegrable.ae_hasDerivAt_integral` (no Rademacher theorem needed).
- In the comparison `κ = g(F t₁)`.

## Implementation notes (Rearrangement)
- `setLIntegral_le`: measurability of `Ω` was not used and has been removed.
- The kernel is `k = F'·g(F)` with `g` the right derivative of `G`. Since `G > 0`, `g > 0` on `(0,b)` and `G = ∫_0 g` follows from FTC on compact subintervals and monotone convergence.
- The layer cake for `∫_Ω G(F(u))` and for `profileIntegral` is one lemma (`lintegral_comp_eq_kernel`), applied to `m.restrict Ω` and to `ν⁻¹` on `massInterval a`.
- Theorem 1.3 is used as `∫kμ ≤ ∫kν` (`kernel_mu_le_nu`): the right side of (1.6) is `∫G(F(ν⁻¹))`, by `extIntegral_eq_of_measure_eq` applied to `ν⁻¹`.
- The private lemmas of `Crossing` on `F` (positivity, image of `Iic`) are proved again here.
