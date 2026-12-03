# Unbounded Regularity of Irredundant Apolar Schemes: Complete Resolution of `ARXP-30028` Problem 5

[![Verify Lean 4](https://github.com/sntntHb/apolar-irredundant-regularity-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/apolar-irredundant-regularity-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776977.svg)](https://doi.org/10.5281/zenodo.24776977)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776976.svg)](https://doi.org/10.5281/zenodo.24776976)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4134](https://img.shields.io/badge/unsolved--science-PR%20%234134-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4134)

This repository resolves **Part 1, Section 1.2, Problem 5** from *Geometry of Tensors: Open problems and research directions* ([arXiv:2304.10570v1](https://arxiv.org/abs/2304.10570v1), 2023):

> **Problem 5:** Determine the maximum possible value of $\mathrm{reg}(\mathbb{X})$ for the regularity of an irredundant scheme apolar to a form $f \in S^d V$.

We give a complete unconditional answer across every vector space dimension $\dim V \ge 1$ and every degree $d \ge 1$, formalized in pure Lean 4 (`v4.36.0`) core and verified over exact rationals in Python.

---

## Summary of Main Results

| Dimension | Verdict | Exact Maximum / Witness |
|---|---|---|
| $\dim V = 1$ ($\mathbb{P}^0$) | **BOUNDED** | Unique nonempty subscheme `P^0` of degree `1`: $\max \mathrm{reg}(S/I) = 0$ ($\max \mathrm{reg}(I) = 1$). |
| $\dim V = 2$ ($\mathbb{P}^1$, binary forms, $d \ge 1$) | **SHARPLY BOUNDED** | $\max \mathrm{reg}(S/I) = d$ and $\max \mathrm{reg}(I) = d + 1$, attained by $V(\partial_0^{d+1})$ apolar to $x_0^d$ (`binary_sharpness_monomZ0`), while any split binary form of degree $r \ge d+2$ has a proper apolar divisor of degree $r-1 \ge d+1$ (`binary_not_irredundant_above_d_plus_1`). |
| $\dim V \ge 3$ ($\mathbb{P}^n$, $n \ge 2$, any $d \ge 1$) | **UNBOUNDED** ($+\infty$) | No finite upper bound exists (`regularity_unbounded_for_irredundant_apolar`), even when $\mathbb{X}$ is restricted to **curvilinear, smoothable, local Gorenstein** schemes and even when $f$ is a **smooth Fermat form**. |

> **Relation to prior work:** Bernardi & Taufer (2020) proved $d$-regularity for reduced schemes and degree-2 schemes; Bernardi, Oneto & Taufer (*J. Math. Pures Appl.* 2024, [arXiv:2309.12961](https://arxiv.org/abs/2309.12961)) proved $d$-regularity for irredundant apolar schemes of length $\le 2d+1$ and minimal tangential decompositions while giving quartic failures of $d$-regularity, leaving the supremum in Problem 5 open.

---

## Explicit Unbounded Families in $\dim V \ge 3$

1. **Curvilinear smoothable Gorenstein family (`SchemeXdk`):** For any $d \ge 1$ and any integer $k > d$, define $X_{d,k} \subset \mathbb{P}^2 \subseteq \mathbb{P}^n$ on the chart $x_0 \ne 0$ by
   $$J_{d,k} = (y_1 - y_2^k,\; y_2^{dk + 1},\; y_3, \dots, y_n).$$
   Then $\deg = dk + 1$, the coordinate ring is isomorphic to $k[y_2]/(y_2^{dk+1})$, $(I \cap k[x_0,y_1,y_2])_t = 0$ for all $t \le d$ by uniqueness of base $k$ digits (`evForm3_inj_le_d`, hence apolar to every form of degree $d$, `apolar_Xdk`), every nonzero proper ideal in the local ring contains the 1-dimensional socle $y_2^{dk} \equiv y_1^d$ which fails to annihilate $x_0^d + y_1^d + y_2^d$ or $y_1^d$ (`irredundant_Xdk_fermat`), and the Hilbert function stabilizes sharply at
   $$\mathrm{reg}(S/I) = d + k - 2, \qquad \mathrm{reg}(I) = d + k - 1 \xrightarrow{k \to \infty} +\infty.$$
2. **Smooth Fermat extension in $\mathbb{P}^n$:** For $f = x_0^d + y_1^d + \dots + y_n^d$ and $k \ge d + 1$, the local Gorenstein ideal
   $$J_{d,k}^{(n)} = \big( y_1^d + y_2^k,\; y_3^d + y_2^k, \dots, y_n^d + y_2^k,\; \{y_i y_j\}_{1 \le i < j \le n},\; y_2^{k+1} \big)$$
   has degree $1 + (n-1)(d-1) + k$, 1-dimensional socle $y_2^k = -y_1^d$ making it irredundant for $f$, and exact regularity $\mathrm{reg}(S/I) = k - 1 \to +\infty$.

---

## Repository Contents

* [ApolarIrredundantRegularity.lean](ApolarIrredundantRegularity.lean) — Pure Lean 4 (`v4.36.0`) core formalization (1,177 lines, zero external imports, standard axioms `[propext, Classical.choice, Quot.sound]` only).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python verifier using exact `Fraction` Gaussian elimination across curvilinear families, smooth Fermat families, and the binary dichotomy (exit code `0`).
* [paper/apolar_irredundant_regularity.tex](paper/apolar_irredundant_regularity.tex) — Standalone LaTeX manuscript with complete proofs and 2020–2026 literature context.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean ApolarIrredundantRegularity.lean
python verify_all.py
```
