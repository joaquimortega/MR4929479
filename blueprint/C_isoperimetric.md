# C. Isoperimetric inequalities (`Isoperimetric/*`)

The paper quotes (1.1) for the sphere (Lévy), the plane and the hyperbolic plane from Osserman's survey. We prove the three by two-point symmetrization.
`vol`, `ℋ`, `n` as in B; `A_ε` = open `ε`-neighbourhood (`Metric.thickening`) for the Riemannian distance.

## C1. `Minkowski.lean`
Let `Γ=∂A`, compact. If `ℋ(Γ)=∞` there is nothing to prove. Fix `η>0`.
1. *Local graphs.* For `p∈Γ` take a frozen chart `φ` with constant `1+η` (B1). `ρ∘φ⁻¹` has nonzero gradient at `φ(p)`; (gradient bound of `exists_frozenChart`); after a rotation it is a positive multiple of the last coordinate vector, so `{ρ<0}={z<g(y)}`. By the implicit function theorem, in a small cylinder `C=B'×(-l,l)` (after a translation) `φ(A)∩C={(y,z): z<g(y)}`, `g` of class `C¹` with `|∇g| ≤ η` (`g` is `η`-Lipschitz on the ball `B'`), and `φ(Γ)∩C` is its graph.
2. *Pieces.* By compactness finitely many open sets `N_i=φ_i⁻¹(smaller cylinder)` cover `Γ`; choose the radii of the bases `B'_i` so that `ℋ(Γ∩∂N_i)=0` (all but countably many radii, since `ℋ(Γ)<∞`: disjoint sets). `K_i=(Γ∩N̄_i)∖⋃_{j<i}N_j` are compact, cover `Γ`, and `Σℋ(K_i)=ℋ(Γ)`.
3. *One piece.* Let `P_i⊂ℝ^{n-1}` be the projection to the base of `φ_i(K_i)`, compact, `|P_i| ≤ μHE[n-1](φ_i(K_i)) ≤ (1+η)^{n-1}ℋ(K_i)` (projection is 1-Lipschitz). Let `x∉A` with `d(x,q)<ε`, `q∈K_i`, `ε` small. Then `φ_i(x)=(y,z)∈C_i`, `|φ_i(x)-φ_i(q)|<(1+η)ε=:ε'`, `z ≥ g(y)`, and
   `z-g(y) ≤ |z-g(y_q)|+η|y-y_q| ≤ (1+η)ε'`, `|y-y_q|<ε'`. So `φ_i` maps these `x` into `{(y,z): y∈(P_i)_{ε'}, 0 ≤ z-g(y) ≤ (1+η)ε'}`, of measure `(1+η)ε'|(P_i)_{ε'}|` (Fubini). So their volume is at most `(1+η)^{n+2}ε|(P_i)_{ε'}|`.
4. *Sum.* If `x∈(Ā)_ε∖A` then `d(x,Γ)<ε`: a curve of length `<ε` from `x` to a point of `Ā` meets `Γ` (connectedness; `Manifold.riemannianEDist` is an infimum of lengths, a piece of the curve is not longer). So `vol(Ā_ε) ≤ vol(A)+Σ_i(1+η)^{n+2}ε|(P_i)_{ε'}|`. As `ε→0`, `|(P_i)_{ε'}|→|P_i|` (compact). So for small `ε` the sum is `≤ ε((1+η)^{2n+2}ℋ(Γ)+η)`, `<εr` if `η` is small.
   `n=1`: `ℝ⁰` is a point, graphs are points; the argument is the same (`μHE[0]` = counting measure).

## C2. `Polarization.lean`
From the axioms: if `s x=0` then `σx=x` (`dist_le` with `y=σx`: `d(x,σx) ≤ d(x,x)`). `s x ≥ 0 ∨ s(σx) ≥ 0`. `A^σ=polarization σ s A`.
- **measure_polarization.** On `{s=0}`, `A^σ=A`. On `{s>0}` it is `A∪σA`, on `{s<0}` it is `A∩σA`. `m(A∩σA∩{s<0})=m(A∩σA∩{s>0})` (σ preserves `m`), so `m(A^σ∩{s≠0})=m((A∪σA)∩{s>0})+m((A∩σA)∩{s>0})=m(A∩{s>0})+m(σA∩{s>0})=m(A∩{s≠0})`. (Values may be `∞`; use `measure_union_add_inter`.)
- **thickening_polarization_subset.** `x`, `a∈A^σ`, `d(x,a)<ε`. If `a∈A∩σA`: `d(σx,σa)<ε`, so `x,σx∈A_ε`. Otherwise `s a ≥ 0` and `a∈A` or `σa∈A`. If `s x ≥ 0`: `x∈A_ε` or `σx∈A_ε`. If `s x<0`: `s(σx)>0`, so `d(σx,a) ≤ d(σx,σa)=d(x,a)<ε`; also `d(x,σa)=d(σx,a)<ε`; whether `a∈A` or `σa∈A`, both `x,σx∈A_ε`.
- **measure_thickening_ball_le.** `B=ball o r`, `m B ≤ m A`; `r ≤ 0` is trivial (`B=∅`). Let `R>0`, `A⊂closedBall o R`, `R ≥ r`.
  𝒞 = nonempty compact `C⊂closedBall o R` with `m A ≤ m C` and `m(C_ε) ≤ m(A_ε)`. (`A=∅` ⇒ `m B=0` ⇒ `B=∅`.)
  *Closed for the Hausdorff distance*: `C_k→C`. `C_k⊂C_{ε'}` eventually, so `m C=lim_{ε'}m(cthickening ε' C) ≥ limsup m C_k`. For `ε'<ε`, `C_{ε'}⊂(C_k)_ε` eventually, so `m(C_{ε'}) ≤ m(A_ε)`, and `C_ε=⋃C_{ε'}`. The nonempty compacts of `closedBall o R` are compact for the Hausdorff distance (`NonemptyCompacts` of a compact space).
  *Maximum*: `Ψ(C)=∫_C w dm` with `w(x)=(R+1-d(o,x))⁺`, continuous, bounded and strictly decreasing in `d(o,x)` on `closedBall o R`. `Ψ` is upper semicontinuous on 𝒞 (`C_k⊂C_{ε'}` eventually), so it has a maximum at some `C∈𝒞`. Claim: `m(B∖C)=0`. (The more obvious functional `m(C∩B)` is not upper semicontinuous, as `B` is open.)
  *Effect of a polarization with `s o ≥ 0`*: then `d(o,x) ≤ d(o,σx)` if `s x ≥ 0`, so `Ψ(C^σ)-Ψ(C)=∫_{s x>0, x∉C, σx∈C}(w(x)-w(σx))dm ≥ 0`, and it is `>0` if the set of `x` with `s x>0`, `x∉C`, `σx∈C`, `d(o,x)<d(o,σx)` has positive measure.
  *Density*: suppose `m(B∖C)>0`. Then also `m(C∖B)>0`, because `m C ≥ m A ≥ m B` and the measures are finite. Let `x`, `y` be density points of `B∖C`, `C∖B` (`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`), so `d(o,x)<r ≤ d(o,y)`, `x∈B∖C`, `y∈C∖B`. Let `σ` with `σx=y`, `s x>0`. `s o ≥ 0`: otherwise `s(σo)>0` and `d(o,y)=d(σo,x) ≤ d(σo,σx)=d(o,x)`, false.
  For small `δ`, `σ(ball x δ)=ball y δ`, `s>0` on `ball x δ`, more than half of `ball x δ` is in `B∖C` and more than half of `ball y δ` in `C∖B`. So the set of `z∈ball x δ` with `z∈B∖C`, `σz∈C∖B` has positive measure, and `d(o,z)<r ≤ d(o,σz)`. So `Ψ(C^σ)>Ψ(C)`.
  `C^σ∈𝒞`: compact (`(C∩σC)∪({s ≥ 0}∩(C∪σC))`); in `closedBall o R` (`d(o,x) ≤ d(o,σx)` if `s x ≥ 0`); `m C^σ=m C`; `m((C^σ)_ε) ≤ m((C_ε)^σ)=m(C_ε)`. Contradiction.
  So `m(B∖C)=0`; `B∖C` is open, so empty (`IsOpenPosMeasure`): `B⊂C`, and `m(B_ε) ≤ m(C_ε) ≤ m(A_ε)`.

## C3. `Model.lean`
Let `A` be as in (1.1), `v r=|A|`, `r∈(0,R)`. If `ℋ(∂A)=∞` clear. For `q>ℋ(∂A)` C1 gives `vol(Ā_ε) ≤ v(r)+εq`; `ε→0`: `vol Ā=v(r)`. `hthick` for `Ā`: `v(r+ε) ≤ v(r)+εq` for small `ε>0`, so `v'(r) ≤ q`, so `v'(r) ≤ ℋ(∂A)`. Square.

## C4. `Plane.lean`
Riemannian distance of `ℂ` = Euclidean (`IsRiemannianManifold` instance of Mathlib for normed spaces), `vol=volume` (`VolumeDensity/InnerProductSpace`). `v=πr²`, `v'=2πr`, `R=∞`. Reflection for `x≠y`: orthogonal reflection in the bisector, `s z=⟪z-(x+y)/2, x-y⟫`; `dist_le`: `|z-σw|²-|z-w|²=4⟨z-m,e⟩⟨w-m,e⟩ ≥ 0`, `e` unit, `m` midpoint. `ball_ε=ball(r+ε)`.

## C5. `SphereArea.lean`, `Sphere.lean`
- **map_riemannianVolume_sphere_eq.** `z(x)=(x₀+ix₁)/(1-x₂)`, inverse `z↦(2Re z,2Im z,|z|²-1)/(1+|z|²)`, a conformal immersion `Ψ: ℂ→S²` with factor `2/(1+|z|²)` (Tau Ceti `Sphere/Stereographic`: `inner_fderiv_stereoInvFunAux_two_smul`), image `S²∖{N}`. `vol(Ψ(B))=∫_B(2/(1+|z|²))²` (area formula, `VolumeDensity/AreaFormula`), and `4/(1+|z|²)²=4π·(π(1+|z|²)²)⁻¹`. `{N}` is null.
- **cap.** The area is invariant under rotations (`VolumeDensity/Isometry`, `LinearIsometryEquiv.unitSphereRiemannianIsometry`), and rotations act transitively: `o` = south pole `-e₂`, `cos angle=-x₂=(1-|z|²)/(1+|z|²)`, so the cap is `|z|<tan(r/2)` (`r<π`) and `4π·m(|z|<ϱ)=4πϱ²/(1+ϱ²)=4πsin²(r/2)=2π(1-cos r)`. `r=π`: complement of a point.
- **isoperimetric.** Metric: `Sphere/Distance` (`riemannianEDist = angle`). The Riemannian metric is **not** the instance on `sphere`; work with `letI := MetricSpace.ofRiemannianMetric …` (or a private type synonym), and get `BorelSpace`, `ProperSpace` (compact) for it. Doubling: `1-cos 2r ≤ 4(1-cos r)`. Reflection: linear reflection in `(x-y)^⊥`, `s z=⟪z,x-y⟫`; `⟪z,w⟫-⟪z,σw⟫=2⟨z,e⟩⟨w,e⟩ ≥ 0` and `arccos` is decreasing.
  `v=2π(1-cos r)`, `v'=2π sin r`, `v'²=4πv-v²`, `R=π`, `|M|=4π`. `ball_ε ⊇ ball(r+ε)` for `r+ε<π` (great circles; or density of the length metric).

## C6. `HyperbolicArea.lean`, `Hyperbolic.lean`
- **map_…upperHalfPlane_eq.** `vol` on `ℍ` is `dxdy/y²`: Tau Ceti `UpperHalfPlane.riemannianVolume_eq_volume` (search for it), invariance under `GL(2,ℝ)` in `UpperHalfPlane/PSL/Action`; `z↦1/z̄` is the action of a matrix of determinant `-1` (`glToIsom`). `discCoordinate I τ=(τ-i)/(τ+i)`, inverse `w↦i(1+w)/(1-w)`, derivative `2i/(1-w)²`, `Im=(1-|w|²)/|1-w|²`: `dxdy/y²=4/(1-|w|²)² dw=4π·(π(1-|w|²)²)⁻¹dw`.
- **ball.** Transitive isometries, `o=i`; `|w|=tanh(d/2)` (`norm_discCoordinate`); `4π·ϱ²/(1-ϱ²)=4π sinh²(r/2)=2π(cosh r-1)`.
- **isoperimetric.** Distance: instance of `ℍ`, `isRiemannianManifold_upperHalfPlane`. Doubling: `cosh 2r-1 ≤ C(cosh r-1)` for `r ≤ 1` (local). Reflection for `x≠y`: `exists_geodesicLine_zero_eq_and_dist_eq`, shift by `d/2`: `x=g·(ie^{-d/2})`, `y=g·(ie^{d/2})`; `σ=g∘(z↦1/z̄)∘g⁻¹`, `s z=1-|g⁻¹z|²` normalized so that `s∘σ=-s`: `s z=(1-|w|²)/(1+|w|²)`, `w=g⁻¹z`. `dist_le`: `cosh d(z,w)=1+|z-w|²/(2 Im z Im w)`; `|z-1/w̄|²|w|²-|z-w|²=(1-|z|²)(1-|w|²)`-type identity (compute; `Im(1/w̄)=Im w/|w|²`). Or use `Geodesic/Reflection` of Tau Ceti.
  `v=2π(cosh r-1)`, `v'=2π sinh r`, `v'²=4πv+v²`, `R=∞`. `ball_ε=ball(r+ε)`: geodesics.

## Implementation notes
* C2, C4: proved as written. Closedness of the family is obtained from semicontinuity of the measures in
  `NonemptyCompacts` (no sequences). `thickening_ofRiemannianMetric` is in `Isoperimetric/Thickening.lean`
  (for `ℂ` and `ℍ`).
* C6: proved as written. The reflection is `h ∘ (z ↦ 1/z̄) ∘ h⁻¹` with `h ∈ GL(2,ℝ)`; `dist_le` uses
  `|1 - a b̄|² - |a - b|² = (1-|a|²)(1-|b|²)`. The disc measure of a disc uses the polar coordinates of
  `AnalysisToolkit.Complex.Polar`. Doubling is shown with `sinh (3a) = 3 sinh a + 4 sinh³ a`.
* C5 (`SphereArea`): proved as written, with the area formula applied to `Ψ` read as a map into `ℝ³`
  (so that only `map_subtypeVal_riemannianVolume_sphere_eq_…` is needed, no metric on the sphere). The
  rotation invariance in the cap is that of `μHE[2]` in `ℝ³`, for a reflection which sends `o` to the
  south pole. The total area is `riemannianVolume_sphere_univ`.
* C5 (`Sphere`): proved as written; the round metric is a local instance `roundMetric` (with priority
  over the metric of `ℝ³`). The inclusion `ball (r + ε) ⊆ (ball r)_ε` is by great circles.
## Implementation notes (C1, C3)
- C1 is split into `Minkowski/{Euclidean,GraphChart,Pieces}.lean`.
- Step 1: the implicit function theorem is replaced by the estimate of strict differentiability (`|h w - h w' - c dz| ≤ δ c |w - w'|`, `δ = η/(1+η)`) and the intermediate value theorem (`exists_lipschitz_graph`).
- Step 2: instead of the topological boundary of `N_i`, the closed box minus the open box is used; only the radius of the base varies (the heights of the boxes are fixed, and `∂A` does not reach the top or bottom).
- Step 4: the final bound is `(1+η)^{2n+1} ℋ(Γ) < r`; no additive `η` is needed.
