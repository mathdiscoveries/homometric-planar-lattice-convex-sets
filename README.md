# Homometric planar lattice-convex sets: geometric constructibility and classification (Averkov-Langfeld Questions 2.4 & 2.7)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/homometric-planar-lattice-convex-sets
- **Repository:** https://github.com/mathdiscoveries/homometric-planar-lattice-convex-sets
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **G. Averkov, B. Langfeld**, *"On the reconstruction of planar lattice-convex sets from the covariogram"* ([arXiv:1011.5530](https://arxiv.org/abs/1011.5530)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). --2 discrete covariogram framework; p. 4--5 Rosenblatt--Seymour summary; Question 2.4 (p. 5, geometric constructibility in K(Z^2)); Theorem 2.5 and Corollary 2.6.
- **G. Averkov, B. Langfeld**, *"Homometry and direct-sum decompositions of lattice-convex sets"* ([arXiv:1412.7676](https://arxiv.org/abs/1412.7676)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Proposition 1.1 (direct-sum homometry and central-symmetry criterion); Theorem 2.4 (p. 8, planar lattice-tiling classification recovering the Corollary 2.6 family); Problem 2.5.
- **G. Averkov, G. Bianchi**, *"Confirmation of Matheron's conjecture on the covariogram of a planar convex body"* ([doi:10.4171/JEMS/179](https://doi.org/10.4171/JEMS/179)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Continuous planar Matheron conjecture: every planar convex body is uniquely determined by its continuous covariogram up to translations and reflections.
- **A. Daurat, Y. Gérard, M. Nivat**, *"Some necessary clarifications about the chords' problem and the Partial Digest Problem"* ([doi:10.1016/j.tcs.2005.05.021](https://doi.org/10.1016/j.tcs.2005.05.021)) — Independent initiation of the planar lattice-convex covariogram problem and early counterexamples (Theoret. Comput. Sci. 347 (2005), no. 1--2, 432--436).
- **R. J. Gardner, P. Gronchi, C. Zong**, *"Sums, Projections, and Sections of Lattice Sets, and the Discrete Covariogram"* ([doi:10.1007/s00454-005-1169-z](https://doi.org/10.1007/s00454-005-1169-z)) — Historical attribution for posing the discrete covariogram problem for lattice-convex sets in `K(Z^2)` (Discrete Comput. Geom. 34 (2005), no. 3, 391--409).
- **J. Rosenblatt, P. D. Seymour**, *"The Structure of Homometric Sets"* ([doi:10.1137/0603035](https://doi.org/10.1137/0603035)) — Historical attribution for the group-ring autocorrelation factorization `f_K = h_1 h_2`, `f_L = +/- x^c h_1 h_2^*` (SIAM J. Algebraic Discrete Methods 3 (1982), no. 3, 343--350); proved self-contained in this Lean 4 library (`SmallWidth.lean`).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
