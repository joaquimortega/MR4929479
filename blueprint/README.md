# Blueprint: the monotonicity theorem for subharmonic functions on manifolds

These documents are the plans that the implementers used. The section "Implementation notes" at the end of each one says what is different in the final proofs; the module docstrings describe the final state.

After the implementation the volume and the Laplacian of the statements were defined again with notions of Mathlib only (`volumeMeasure`, `laplacian` in `Defs`), because the definitions of Tau Ceti cannot be copied exactly into the self-contained file for the comparator. `Geometry/Bridge` proves that they are the same as those of Tau Ceti (`riemannianVolume`, `laplaceBeltrami`), which the documents use.

| Document | Files | Paper |
|---|---|---|
| A_measure | `ODE`, `Crossing`, `Rearrangement`, `Applications/Exponential` | Lemma 3.1, Theorems 1.3, 5.1 |
| B_geometry | `Geometry/{Hausdorff,Bridge,Coarea,Morse,SmallBalls,LaplacianContinuity}`, `Distribution`, `Main` | Section 2, Appendix, Theorems 1.1, 1.2 |
| C_isoperimetric | `Isoperimetric/*` | quoted in the paper; proved here |
| D_applications | `Applications/*` | Sections 4 and 5 |

Order of the imports: `Defs → {ODE, Crossing → Rearrangement → Exponential, Hausdorff → Bridge → {Coarea → Morse, SmallBalls, Minkowski}, Polarization, SphereArea, HyperbolicArea}`,
`{ODE, Morse, SmallBalls} → Distribution → Main`, `{Minkowski, Polarization} → Model → {Plane, Sphere, Hyperbolic} → Applications`.
