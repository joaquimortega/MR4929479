# Notebook: corrections, clarifications and simplifications

Paper: A. Kulikov, F. Nicola, J. Ortega-Cerdà, P. Tilli, *A monotonicity theorem for subharmonic functions on manifolds*, Adv. Math. 479 (2025) 110423.
Page numbers are those of the journal. The main results are correct. The corrections affect some hypotheses, the cases of equality for linear `G`, and some constants.

## Corrections

**1. Proof of Theorem 1.1 (p. 5): Sard's theorem and smoothness of the level sets.** Sard's theorem for a real function on a manifold of dimension `n` needs class `Cⁿ`; here `u` is only `C²`. It is not needed: the critical points of a Morse function are isolated, so there are
countably many critical values. A second point: for `u ∈ C²` the set `{u ≥ t}` has only a `C²` boundary, while (1.1) is assumed for smooth boundaries. The formalization proves Theorem 1.1 first for `C^∞` Morse functions; then Theorem 1.2 by approximation, as in the Appendix (smooth Morse functions are dense);
and then Theorem 1.1 for `C²` functions by differentiating the inequality of Theorem 1.2. So (1.2) holds almost everywhere for every `C²` function; the Morse hypothesis is needed only for the absolute continuity.

**2. Theorem 1.2 (p. 3): existence of the solution on compact manifolds.** The bound `g ≤ μ` prevents the blow-up of `g`, but on a compact manifold `g` could also reach the value `|M|`, where the equation stops (`H` is only defined on `(0,|M|)`). Example: the unit circle, `H = 4`, `u = cos`, `c = 1`. Then `g(t)² = g(t₂)² + 8(t₂-t)`, and `g` reaches `2π` in finite time, so `D(t₁,t₂,μ(t₂))` does not exist for `t₁` very negative.
If `n ≥ 2` it does not happen: the complements of small balls in (1.1) give `H(x) ≤ C(|M| - x)` near `|M|`. The formalized theorem assumes `n ≥ 2` if `M` is compact; the comparison with a solution that exists (`isODESolution_le`) holds in every dimension, and this is what Theorem 1.3 uses.

**3. Theorem 1.3 (p. 3): `F` must be strictly increasing.** The proof of Lemma 3.1 uses that `F'` is not identically zero on any interval.

**4. Lemma 3.1 (p. 6): strict inequalities.** Theorem 1.2 gives `μ(t) ≥ μ₀(t)` for `t ≤ t₂`; the strict inequality needs also the uniqueness of the solutions of (1.3).

**5. Theorems 5.1–5.4 (pp. 14–16): equality when `Ω` has full measure and `G` is linear.** If `G(x) = ax` and `Ω = M` up to a null set, both sides of (5.1) are equal to `a` for **every** `u`, by the normalization (1.5). So the condition `|u⁻¹([t,∞))| = μ₀(t)` is not necessary for equality. The statement is correct if `|Ω| < |M|`, for every `G`,
and if `|Ω| = |M|` for `G` not linear. In the proof, the limit of `ϕ` at `|M|` is `≥ 0`, and `> 0` only if `G` is not linear; the lower limit of the integral in the last display must be `-∞`. The formal statements contain the three cases.

**6. Section 4.2 and Theorem 5.3: the constant.** `∫_ℂ exp(-pα|z|²/2) dA = 2π/(pα)`, so the normalization that gives norm 1 to the coherent states is `pα/(2π)`, not `pα/π`; in the proof, `F(t) = (pα/2π)eᵖᵗ` is correct. The first display of 4.2 has the weight `e^{-α|z|²}`, for which `pα/π` is right; the weight used in the rest of the section is `e^{-α|z|²/2}`, and the constant was not changed with it.

**7. Theorem 4.2: uniqueness needs `G` continuous at 1.** The theorem is stated for convex `G`, and a convex function on `[0,1]` can jump at 1. With `G = 0` on `[0,1)` and `G(1) = 1` the functional is 0 for every `f`, and all `f` are maximizers. The inequality is true for every convex `G`, and it is proved in this generality.

**8. Section 4.3.** The Laplacian is `π(1-|z|²)²Δ_e`, not `π(1+|z|²)²Δ_e`; the bound `-4πα/p` is correct. The norm needs `α > 1`.

**9. Theorem 5.4.** The integral in (5.6) is over `Ω`, `Ω ⊂ 𝔻`, and the superlevel sets are those of `|f(z)|(1-|z|²)^(α/p)`.

**10. The comments on (4.2) and on Theorem 5.2.** The equality in (4.2) characterizes the coherent states for `p < q`, not for `p = q`. The functions `c z^j` also give equality, and they are not multiples of `K_j(·,w)` with `w ∈ ℂ` (they correspond to `w = ∞`). In Theorem 5.2 the superlevel sets are spherical caps; in `ℂ` such a set can be the exterior of a disc (for `f = z^j`) or a half-plane.

**11. Misprints.** Appendix: "`u` is locally absolutely continuous" should be `μ`. 4.2: "Wehrt". 4.3: "straitforward". Theorem 5.3: "up a unimodular factor".

## Clarifications

- **Remarks 1.4 and 2.1** are included in the formal theorems, which are stated for a function of class `C²` on an open set `U`, above a level `τ`.
- **Values in `[-∞,∞]`.** The integrals of (1.6), (4.4) and (4.6) can be `-∞`. In Lean `extIntegral` is the integral of the positive part minus that of the negative part, in `[-∞,∞]`.
- **Volume and Laplacian.** The volume is the `n`-dimensional Hausdorff measure of the Riemannian distance, normalized as in Euclidean space, and `Δ` is the trace of the Levi-Civita derivative of the gradient. `Geometry/Bridge.lean` proves that they are the Riemannian volume and the Laplace–Beltrami operator of Tau Ceti. In this way the statements use Mathlib only.
  The isoperimetric inequalities of the sphere and of the half-plane are stated for every Riemannian structure with the given inner product; there is exactly one.
- **Range of the theorems.** The dimension is at least 1. The inequality (1.1) is assumed only for `0 < |A| < |M|`. In Theorems 1.3 and 5.1 `F` is only of class `C¹`, and `μ₀ < |M|` is a hypothesis. Theorem 5.1 is proved also in the situation of Remark 1.4, if `|M ∖ U| = 0`.
  In Theorems 4.1 and 5.2 `j ≥ 1`: for `j = 0` the normalized functions are the constants of modulus 1, and the only coherent state is 1.
- **Coherent states are competitors.** That they are normalized and belong to the spaces is stated and proved separately (`blochNorm_blochState`, `isGlauberNormalized_glauberState`, `isDiscNormalized_discState` and others). This confirms the constant of entry 6.
- **Hypersurface measure.** `|∂A|` is the `(n-1)`-dimensional Hausdorff measure of the Riemannian distance, normalized as in Euclidean space.
- **Radii.** The paper uses the sphere of area 1 and the hyperbolic plane with measure `dxdy/(π(1-|z|²)²)`. In Lean the geometric part is for the unit sphere and the upper half-plane of curvature `-1`; the areas differ by the factor `4π`.
- **Theorem 4.1, (4.2).** The contractive inequality is proved for all `0 < p < q`, with the case of equality; the paper states it for `1 ≤ p ≤ q`.

## Results quoted in the paper and proved here

- **The isoperimetric inequalities** of the sphere (Lévy), the plane and the hyperbolic plane. We use two-point symmetrization (polarization): among the compact sets of given area, discs have the smallest `ε`-neighbourhoods; and the upper Minkowski content of a smooth boundary is at most its length.
- **The coarea formula** on a Riemannian manifold, from the Euclidean one of Tau Ceti, in charts that change distances by a factor `1+ε`.
- **The comparison theorem** for (1.3). The equation is separable, so everything follows from `∫ y/H(y) dy`.
- The density of Morse functions and the formula `∫ f Δg = -∫ ⟨∇f,∇g⟩` are in Tau Ceti.

## Simplifications and deviations

- **Theorem 5.1.** The proof is that of the paper (the function `ϕ` increases up to `μ₀(t₁)`, then decreases to a limit `≥ 0`), but written with the distribution functions, `∫_Ω G(F(u)) ≤ ∫ (G∘F)'(t) min(|Ω|, μ(t)) dt`, without the rearrangement `u*`.
- **Gauss–Green.** Instead of the formula on `{u ≥ t}`, the integral of `φ(u)Δu` for smooth `φ`, and the coarea formula. This gives the inequality for almost every `t`, which is enough.
- **Bloch states.** A polynomial of degree `j` has a root, and a rotation takes the root to the north pole. So we can assume that `u = -∞` there and work in the plane; no extension of `u` to the pole is needed.
