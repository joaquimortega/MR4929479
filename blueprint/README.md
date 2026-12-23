# Blueprint: the monotonicity theorem for subharmonic functions on manifolds

| Document | Files | Paper |
|---|---|---|
| A_measure | `ODE`, `Crossing`, `Rearrangement`, `Applications/Exponential` | Lemma 3.1, Theorems 1.3, 5.1 |
| B_geometry | `Geometry/{Hausdorff,Coarea,Morse,SmallBalls}`, `Distribution`, `Main` | Section 2, Appendix, Theorems 1.1, 1.2 |
| C_isoperimetric | `Isoperimetric/*` | quoted in the paper; proved here |
| D_applications | `Applications/*` | Sections 4 and 5 |

Order of the imports: `Defs → {ODE, Crossing → Rearrangement → Exponential, Hausdorff → {Coarea → Morse, SmallBalls, Minkowski}, Polarization, SphereArea, HyperbolicArea}`,
`{ODE, Morse, SmallBalls} → Distribution → Main`, `{Minkowski, Polarization} → Model → {Plane, Sphere, Hyperbolic} → Applications`.
