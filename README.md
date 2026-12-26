# Unconditional Dirichlet Tensor-Power Pólya Inequalities and the Asymptotic Spectrum of Spectral Measures

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-26. (DOI: [10.5281/zenodo.25662464](https://doi.org/10.5281/zenodo.25662464))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25662464.svg)](https://doi.org/10.5281/zenodo.25662464)

Pólya conjectured that the number of Dirichlet eigenvalues of a bounded domain up to an energy never exceeds the Weyl term. The paper proves this for all sufficiently high Cartesian powers of every bounded smooth domain of dimension at least two, whether or not the domain itself is known to satisfy it.

## Main results

- **Tensor powers.** Let `Ω` in `R^d`, `d >= 2`, be a bounded Lipschitz open set with `N(Ω;τ) <= W(Ω;τ) + C τ^((d-1)/2)` for all `τ >= 0`. Then there is an `n_0(Ω)` such that `Ω^n` satisfies `N <= W` at every energy, for every `n >= n_0`.
- **Smooth domains.** The hypothesis is a theorem of Seeley, Ivrii and Pham The Lai for bounded domains with smooth boundary, so the result is unconditional for these. It covers every ellipsoid in `R^3`.
- **An extra factor.** For `n >= n_0(Ω)`, the product of `Ω^n` with any bounded open set satisfies `N <= W` as well.
- **Asymptotic spectrum.** The monotone semiring homomorphisms on polynomially bounded spectral measures are exactly the heat traces and the mass at zero. Two explicit measures show that, in this semiring, strict heat trace inequalities do not decide the inequality for large powers.

The number `n_0` comes from an existence argument and is not computed. Neumann boundary conditions and domains without the Weyl remainder hypothesis lie outside the scope of this paper.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `dirichlet-tensor-power-polya.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 |
| `code/` | numerical checks and figure script |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | outputs of the checks and of the Lean build, and file checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check      # numerical checks, a few seconds
make figures    # redraws the figures
make pdf        # needs pandoc and xelatex
make lean       # needs elan; downloads the Mathlib cache
```

The Lean project builds without `sorry` and without custom axioms. It checks the assembly of the main theorem from its analytic inputs, the arithmetic of the two example measures, the telescoping identities and the functional equations behind the classification. The analytic inputs (slicing, Markov's inequality, the single-factor deficit and its lifting, and the high-energy regime) are hypotheses of the Lean theorem, collected in the structure `TensorData`. Their proofs are in the paper. The numerical checks are tests on finite ranges and are not part of any proof.

## Cite as

Michaël Perreault, *Unconditional Dirichlet Tensor-Power Pólya Inequalities and the Asymptotic Spectrum of Spectral Measures*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
