# Review rv1: `A_measure` (ODE, Crossing, Rearrangement, Applications/Exponential, and the definitions they use)

Compared with the PDF (Lemma 3.1, Theorem 1.3, Theorem 5.1 with proof, Appendix). I tried to refute every declaration by hand; I also ran a numerical search
(3000 random triples `F, ν, μ` with one crossing, `F'` with zeros in part of them, 5-step `G'`; a check, not a proof) and one Lean file for library names and junk values.

## Verdict per module
| Module | Statements | Proof text |
|---|---|---|
| `Defs` (`massInterval`, `IsODESolution`, `extIntegral`, `IsLinearOn`) | OK, can be frozen | - |
| `ODE` | OK, can be frozen | OK (finding 1) |
| `Crossing` | OK, can be frozen | OK after findings 2, 3, 4 |
| `Rearrangement` | OK, can be frozen | OK (findings 5, 6) |
| `Applications/Exponential` | OK, can be frozen; one lemma to add (finding 8) | OK |

**No blocker. No major.** No counterexample found to any declaration.

## Findings (all minor)
1. **All of `ODE`: `hh : ContDiffOn ℝ 1 h J` is stronger than needed.** Only continuity of `h` on `J` is used (separable equation: `w = y/h y` continuous and positive gives existence *and* uniqueness).
   Fix: `hh : ContinuousOn h (massInterval V)`; callers pass `hiso.contDiffOn.continuousOn`. If `C¹` is kept to look like the paper, say so in the document.
2. **`extIntegral_ne_top`, `extIntegral_le`, `eq_of_extIntegral_eq` (A2, "The function G"): the proof uses that `ν` is antitone, which is not a hypothesis.** `IsNormalizedProfile` gives only continuity, positivity and the limit `0` at `t₀`.
   So "`ν` is bounded by `ν(F⁻¹x*)`" and "the same layer-cake formula for `ν⁻¹` on `(0,V)`" are not available. The statements are still true.
   Fix, for all cases at once: take any `x₁∈(0,b)`, `s₁=F⁻¹(x₁)`. On `t<s₁`: `g⁺(F) ≤ g⁺(x₁)` and `∫F'ν=1`. On `[s₁,t₀)`: `ν ≤ C` (continuous, with a finite limit at `t₀`), and `∫_{s₁}^{t₀}g⁺(F)F' ≤ B(b)<∞`. Delete the two other arguments.
   The same argument with `μ ≤ μ(s₁)` replaces the case distinction for `∫⁻B(F(u))<∞`.
3. **Same place: `g = deriv G` is not monotone as a Lean function** (`deriv G = 0` at a corner), and I found no Mathlib lemma "a convex function is differentiable off a countable set".
   Fix: put `g(x) = derivWithin G (Ioi x) x`; `ConvexOn.monotoneOn_rightDeriv` gives monotonicity on `interior (Icc 0 b)`, `ConvexOn.differentiableWithinAt_Ioi_of_mem_interior` the one-sided derivative,
   and `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` the FTC on `[x,y]⊂(0,b)` without the Lipschitz step.
   Then `deriv G = g` a.e. on `(0,b)` (Tau Ceti `Analysis/Calculus/Rademacher`: `ConvexOn.ae_differentiableAt_of_mem`; import it). For a null set `N`, `∫⁻_{F⁻¹N}F' = |N| = 0`
   (`lintegral_image_eq_lintegral_abs_deriv_mul`, `F` injective), so `deriv G(F)·F'·ν = g(F)·F'·ν` a.e., also where `F'=0`. The same lemma gives `B(F(u)) = ∫_{-∞}^u g⁺(F)F'`.
4. **`extIntegral_eq_of_measure_eq`: `∫F(u)dm=1` and `m{u ≥ t}<∞` are not hypotheses**, but the text uses "`∫F(u)=1`" and σ-finiteness "from `lt_top`".
   Both follow from `heq`. Fix: add the line "from `heq`: `m{u ≥ t}<∞` for `t<t₀`, so for all `t`; `m{u ≥ t₀} ≤ ν(t)→0`; layer cake gives `∫⁻F(u)=∫F'ν=1`". (With fix 2 only the finiteness and the null set are needed.)
5. **`hanti` is redundant in `Rearrangement` and `setLIntegral_exp_le`**: `ν` continuous and injective on `Iio t₀` (`hbij`) is strictly monotone, and `ν>0`, `ν→0` at `t₀` excludes increasing.
   Fix: keep it (the callers have it from `IsODESolution.strictAntiOn`, and it saves a proof) but note this in the docstring, or drop it. No effect on truth.
6. **A3: the paper's proof uses the rearrangement `u*`, the document uses layer cake.** The guide asks for a reason. Fix: add "reason: `∫_0^aG(F(u*)) = ∫k·min(a,μ)` by layer cake, so `ϕ` is the function of the paper and the two monotonicity steps are the same; `u*` is not in Mathlib in this form".
7. **`hK`, `hp` in `Exponential` follow from `hF`** (checked in Lean): `StrictMono` gives `Kp>0`, the limit `0` at `-∞` gives `K>0`. Fix: drop them, or keep them for readability; if they stay, the proofs must use them (unused-variable linter).
8. **Interface A/D: no declaration for "`extIntegral m f = ∫ f` for integrable `f`"**, which D3 needs ("put it here or in `Exponential`"), nor for a.e. equal functions, which D3-D5 need (`d=e^{pu}` only off the zeros of `f`).
   Fix: add to `Exponential` (or `Crossing`) `theorem extIntegral_eq_integral {f : X → ℝ} (hf : Integrable f m) : extIntegral m f = ((∫ x, f x ∂m : ℝ) : EReal)` and
   `theorem extIntegral_congr_ae {f g : X → ℝ} (h : f =ᵐ[m] g) : extIntegral m f = extIntegral m g`; delete the choice in D3.
9. **`README`/`Defs` docstring**: the two sides of (1.6) may be `-∞` but the sentence "one of the two parts is always finite" is a claim about uses, correct by `extIntegral_ne_top`. Fix: cite that theorem there.

## What was checked, point by point
- **`extIntegral`.** `⊤ - ⊤ = ⊥` in `EReal` (Lean). It never occurs in the theorems: `∫⁻f⁺ ≤ ∫⁻B(F u) < ∞`. The lemma `f=β-α ⇒ extIntegral = ∫⁻β-∫⁻α` is right when `∫⁻β<∞`: `β=f⁺+min(α,β)`, `α=f⁻+min(α,β)` and `∫⁻min<∞`.
  `G∘F∘u` is a.e. measurable because `u ≤ t₀` a.e. and `G` is continuous on `[0,b]`; `deriv G` is measurable for every `G` (`measurable_deriv`).
- **`deriv G`.** For `t<t₀`, `F t∈(0,b)` (Lean), so the values of `G` outside `[0,b]` and the points `0`, `b` are never seen. Corners: null, finding 3. An infinite slope at `0` or `b` is allowed and harmless (`B(b)`, `A(b)` are finite since `G` is bounded).
- **`G u` for `u>t₀`** would be junk, but `measure_eq_zero` makes this null. `measure_eq_zero` is right, also when the mass sits exactly at `t₀`.
- **`m.real`.** `lt_top` holds for all `t`, so `m.real` is never the junk `0`. `transfer` gives `n{v ≥ t}<∞` since `ofReal k ≠ 0`.
- **Non-σ-finite `m`**: impossible, `lt_top` and `u` real-valued give `SigmaFinite m` (Lean, 4 lines, no measurability needed).
- **`F'` with zeros**: only density of the open set `{F'>0}` is used; true for `F` strictly increasing and `C¹`. If "increasing" meant non-decreasing, Lemma 3.1 and the equality case would fail (`F` constant on `(t₁,t₀)`, `μ<ν` there and `μ=ν` before); `StrictMono` is the right reading, and the paper's proof uses it.
- **`exists_crossing`**: `t₁` belongs to `{ν ≤ μ}` by left-continuity; the inequalities at the end points agree with the paper. `lt_of_lt` is needed and does not follow from `le_of_le`.
- **`hGc`** cannot be dropped in the equality case: `G(x)=x` on `[0,b)`, `G(b)=b+1` is convex, not linear, and gives equality for all `u`.
- **`hbot`** cannot be dropped: both sides can be `-∞` with `μ≠ν`.
- **`invFunOn`**: `s∈(0,mΩ)⊆(0,m univ)`, or `s=(mΩ).toReal` with `0<mΩ<m univ`: always in the image of `ν`, so it is the unique preimage. `(mΩ).toReal` is used only when `mΩ<⊤`. In `profileIntegral_lt_top`, `ha : a ≤ V` is necessary.
- **End points**: `massInterval a` is `(0,a)`, `(0,∞)` for `a=⊤`, `∅` for `a=0` (Lean); it differs from the paper's `[0,a]` by a null set. For `mΩ=0` both sides are `0`.
- **ODE at the ends**: on `[s,t]` one-sided derivatives; for `s=t` everything is trivial and consistent (`htime` with `a=b` forces `s=t`). The junk value `x/0` at `g=0` never occurs, because `g∈J`. `surjOn` is right for `V=∞` and `V<∞`.
- **A3, both cases (i) and (ii)**, the strict inequality for `μ≠ν`, `0<a<V`, and `a=V=∞`: correct. `min(a,·)` is increasing and 1-Lipschitz, which is the inequality used for `t ≤ t₁`.
- **`setLIntegral_exp_le`**: `{q(a) ≤ e^{pu}} = {ν⁻¹(a) ≤ u}` since `p>0`; `G̃(x)=G(x/K)` has the right end point `F(0)=K`; all four parts follow from A3.

## Claimed error of the paper: equality in Theorem 5.1 for linear `G`, `|Ω|=|M|` — CONFIRMED
The PDF (page 14) says equality holds "if and only if" `μ=μ₀` and `Ω=M` if `|Ω|=|M|`, and stresses "without any further assumption on G (such as non-linearity)". For `G(x)=κx` and `Ω=M` both sides are `κ` for every admissible `u`: left `κ∫F(u)=κ`, right `κ∫F'μ₀=κ`.
Explicit counterexample in the setting of the paper: `M=ℝ²`, `H(x)=4πx`, `F(t)=e^t`, `G(x)=x`, `0<a<c/4`, `u(x)=log(a/π)-a|x|²`. Then `Δu=-4a ≥ -c`, `∫e^u=1`, `μ(t)=(π/a)(log(a/π)-t)⁺`, but
`μ₀(t)=(4π/c)(t₀-t)` with `t₀=log(c/4π)`. So `μ≠μ₀` and (5.1) is an equality for `Ω=M`.
The step that fails is `lim_{s→|M|}ϕ(s)>0`, "from Theorem 1.3": for linear `G` this limit is `0`. For `|Ω|<|M|` the printed claim is right also for linear `G`, since `ϕ` is strictly decreasing near `|M|`; the Lean statement has this.
The same correction is needed in 5.2 (`m(Ω)=1`), 5.3 and 5.4 (`|Ω|=∞`). Also confirmed: in the last display of the proof of 5.1 the lower limit `0` should be `-∞`; in the text after the theorem the domain of `G` should be `[0,F(t₀)]`.

## Faithfulness
Theorem 1.3 and Lemma 3.1 are complete at this level; the converse "equality if `μ=μ₀`" (in the paper's proof) is `extIntegral_eq_of_measure_eq`. Hypotheses are weaker than in the paper (`F` only `C¹`, any measure, `ν` not assumed to solve (1.3)). "`Ω=M`" is correctly read as "up to null sets".
