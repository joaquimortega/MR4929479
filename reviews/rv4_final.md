# Review rv4: `MonoChallenge.lean` with the Mathlib-only definitions

Read against the PDF: all pages as text, and pages 3, 4, 9-16 (statements and formulas) also as images. "Checked in Lean" means a file compiled with `scripts/lbuild --file` (deleted afterwards).

## Verdict
**No blocker. The new definitions are the notions of the paper, and no statement is false or vacuous.** One major point: the statements never say that the coherent states satisfy the normalization, so "the maximum is attained" (4.1, 4.2, 4.3) is only half stated. The other findings are about wording and documentation.

| Statement | Verdict |
|---|---|
| Theorem 1.1 | Faithful. `Nontrivial E` is `n ≥ 1`. |
| Theorem 1.2 | Faithful as corrected (`n ≥ 2` if `M` is compact); m2 on the docstring. |
| Theorem 1.3 | Faithful, with Remark 1.4. `F` of class `C¹` and strictly increasing; `μ₀ < \|M\|` is harmless. |
| Theorem 4.1 | Inequality and uniqueness correct; attainment incomplete (M1). `j ≠ 0` is necessary for uniqueness. |
| Theorem 4.2 | Same (M1). Constant `pα/(2π)` and continuity at `1` as in the notebook. |
| Theorem 4.3 | Same (M1). |
| Theorem 5.1 | Faithful as corrected; docstring wrong for linear `G` and `\|M\| = ∞` (m1). |
| Theorem 5.2 | Faithful as corrected. |
| Theorem 5.3 | Faithful as corrected, with the constant `pα/(2π)`. |
| Theorem 5.4 | Faithful as corrected (`∫` over `Ω`, weight `1-\|z\|²`). |
| Remark 2.1 and the local theorems | Faithful, more general than the paper. |
| Isoperimetric inequalities | Correct; the hypotheses on `g` say what the docstrings say, and such `g` exist. |
| (4.1), (4.2), Wehrl | Faithful; (4.2) for `0 < p < q` is more than the paper. |

## Major
**M1. Theorems 4.1, 4.2, 4.3: that the states are competitors is not stated.** The paper says that the maximum *under the normalization* is attained at the states. The Lean statements say that every normalized `f` has a functional at most that of a state.
That the state is itself normalized (and of degree `≤ j`, entire, holomorphic in the disc) appears nowhere in `MonoChallenge.lean`, and does not follow from the other statements. This matters here: it is exactly the point where the paper has the wrong constant (`pα/π`, notebook 6), and a reader of the challenge file cannot see that `pα/(2π)` is the right one.
*Fix* (cheap, the lemmas are already in the project). Add to `comparator/challenge.json`:
- `natDegree_blochState_le`, `blochNorm_blochState` (`Applications/Bloch`, still `sorry` when I read them);
- `differentiable_glauberState`, `isGlauberNormalized_glauberState` (`Applications/Glauber`);
- `differentiableOn_discState`, `isDiscNormalized_discState` (`Applications/SU11`).

Alternatively, put them as a first conjunct of each theorem. The frozen statements need not change with the first option. In Lean: the lemmas for the Glauber and disc states compile with the standard axioms only.

## Minor
**m1. Theorem 5.1 docstring and NOTEBOOK 5: linear `G`, `|Ω| = |M| = ∞`.** Both say that there is equality for every `u` when `|Ω| = |M|`. If `|M| = ∞`, a set `Ω` can have infinite measure and a complement of positive measure; then the left side of (5.1) is `< a`. The formal statement is right (`↔ Ω =ᵐ univ`), and contradicts its docstring.
*Fix*, docstring: "if `G` is linear, there is equality for every `u` if and only if `Ω = M` up to a null set". NOTEBOOK 5: replace "`|Ω| = |M|`, both sides" by "`Ω = M` up to a null set, both sides".

**m2. Docstring of `exists_isODESolution`: "on a circle the solution reaches the value `|M|` in finite time and stops".** This depends on `H`: it happens for `H = 4`, and not if `H` vanishes to first order at `|M|`. *Fix*: "on a circle the solution can reach".

**m3. NOTEBOOK does not mention the new definitions.** It explains the hypersurface measure but not the volume or the Laplacian. *Fix*, in Clarifications: "**Volume and Laplacian.** `|·|_M` is the `n`-dimensional Hausdorff measure of the Riemannian distance, normalized as in Euclidean space; `Δ` is the trace of the Levi-Civita derivative of the gradient. `Geometry/Bridge.lean` proves that they are the Riemannian volume and the Laplace–Beltrami operator of Tau Ceti. The sphere and the half-plane are stated for every Riemannian structure with the given inner product; there is exactly one."

**m4. Deviations in the statements that NOTEBOOK does not list.** *Fix*: one line for each.
- `j ≠ 0` in 4.1, 4.2, 5.2: for `j = 0` the normalized `f` are the constants of modulus 1 and the only state is `1`.
- `μ₀(t) < |M|` in 1.3 and 5.1 (now only in the docstring of 1.3).
- `|M \ U| = 0` in 5.1, the form of Remark 1.4 for that theorem.
- (1.1) is asked only for `0 < |A| < |M|`, which makes the hypothesis weaker.
- `n ≥ 1`, and `F` only of class `C¹`.

**m5. `laplacian`: the value at bad points is not documented.** If the gradient of `u` is not differentiable at `x`, `leviCivitaConnection` returns `0`, so `laplacian I u x = 0`. It has no effect here (`u` is `C²` on the open set `U`). *Fix*, add to the docstring: "It is `0` where `∇u` is not differentiable."

**m6. `hypersurfaceMeasure`, `n = 0`.** Then `n - 1 = 0` in `ℕ`. All theorems on manifolds exclude it with `Nontrivial E`, but the definitions do not. *Fix*: "used only for `n ≥ 1`".

**m7. NOTEBOOK 10, last sentence.** "the exterior of a disc or a half-plane (`f = z^j`)" reads as if `z^j` gave both; it gives only exteriors of discs. *Fix*: "the exterior of a disc (for `f = z^j`) or a half-plane".

**m8. NOTEBOOK, "proved here".** When I read the sources, every theorem of `Applications/Bloch.lean` was still `sorry` (4.1, 5.2, (4.1), (4.2), Wehrl). The sentence on (4.2) is true only after that merge; run the comparator on all 20 statements then.

**m9. `extIntegral` docstring** cites `SingleCrossing.extIntegral_ne_top`, which is not in `MonoChallenge.lean`. *Fix*: "see ... in `Monotonicity/Crossing.lean`".

**m10. `glauberLog` is in `MonoChallenge.lean`, but no statement uses it.** *Fix*: drop it from the generated file if `make_challenge.py` allows it.

## What was checked
**Definitions.**
- *`volumeMeasure`.* `μHE[d]` is `μH[d]` times the constant that gives Lebesgue measure on `ℝ^d`. The distance is `riemannianEDist` of the structure in scope, and its topology is the given one by definition, so `BorelSpace M` fits. In Lean: the unit sphere has volume `4π`, and on `ℂ` the measure is Lebesgue measure.
- *`hypersurfaceMeasure`.* In Lean: a point of `ℝ` (`n = 1`) has measure `1`.
- *`riemannianGradient`, `laplacian`.* Mathlib proves that its connection is metric and torsion-free. `∇Y x` is the map `v ↦ ∇_v Y`, so the trace is the divergence, with the sign `Δ = div ∇`. The gradient uses the inner product of the structure in scope. In Lean: on `ℂ`, for `u` of class `C²`, `laplacian` is Mathlib's `Δ`.
- *Bridge.* The equalities with Tau Ceti hold under the hypotheses of the main theorems (boundaryless, second countable, smooth metric).

**The hypothesis `hg` (sphere and half-plane).** In Lean, by `rfl`: `inner ℝ v w = g.g.inner x v w`, so the `inner` on the left is the one of `g`. On the right it is the one of `ℝ³` or `ℂ`, because `mvfderiv` has values in the vector space. `TangentSpace` is not reducible, so the inner product of the model space cannot be found by mistake.
Also in Lean: a `g` with these properties exists in both cases, so the theorems are not vacuous. `riemannianBundle_ext` shows that it is unique. Both theorems depend only on the three standard axioms.

**Junk values.**
- `toReal`: superlevel sets are compact, so of finite volume. In (1.1), `|A|` is finite by compact closure, and `toReal ∈ massInterval` excludes `0`.
- `eq_zero` is void for `|M| = ∞`. The empty manifold satisfies (1.1) if `H(0) = 0`, but not the normalization of 1.3.
- Division by `c g`: `c > 0`, and `g > 0` or `μ > 0` wherever the quotient is used.
- `deriv G` is evaluated at `F(t) ∈ (0, F(t₀))`, where `G` is convex; the exceptional `t` are countable since `F` is injective.
- `∫ = 1` (Bochner) forces integrability. `extIntegral` is `-∞` if both parts are infinite.
- `log` occurs in the statements only in the Wehrl entropy, as `0 · log 0 = 0`. The measure of the disc is `0` outside the disc.
- `invFunOn μ₀`: `μ₀` is strictly decreasing from `|M|` to `0` (a limit `L < |M|` at `-∞` would give slope `-H(L)/(cL) ≠ 0`), so the inverse is the true one on `(0, |M|)`.

**Equality cases of 5.1-5.4.** The right side is finite, since `G(x) ≤ x G(b)/b`. So no false equality `∞ = ∞` can occur when `|Ω| = ∞`.

**Constants, recomputed by hand.**
- `H`: `4πx - x²`, `4πx`, `4πx + x²` for curvature `±1, 0`; dividing areas by `4π` gives `4πx(1 ∓ x)`.
- `c = 2πj, 2α, 4πα/p`; `μ₀ = 1 - e^{2t/j}`, `-2πt/α`, `e^{-pt/α} - 1`; `∫F'μ₀ = 1` for the sphere.
- The bounds `(1-s)^{pj/2}`, `e^{-pαs/(2π)}`, `(1+s)^{-α}`.
- The scope of `∫ ... = 1` in the normalizations and of the sign in the Wehrl entropy, from the printed terms with all parentheses.

**NOTEBOOK.** Entries 1-11 were compared with the pages; the errors claimed are real. The example of the circle in entry 2 is right. Only m1 and m7 need a change.
