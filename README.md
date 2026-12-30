# Finite-Field Linear Kneser Theorem, Common-Coordinate Multiplication Rank Bounds, and a Classification-Free Proof of $\mu_3(6) \ge 13$

Version 1.0.0 · Kangsu Kim (KΛRMA Research) · ORCID `0009-0003-3133-8151` · `KARMA082@proton.me` · DOI [10.5281/zenodo.25780002](https://doi.org/10.5281/zenodo.25780002) · [GitHub](https://github.com/karma012382/finite-field-kneser-rank-lean4-v1)

## Overview

For a finite field extension $L/k$ of degree $n = [L:k]$ over $k = \mathbb{F}_q$, the bilinear complexity (tensor rank) $\mu_q(n)$ is the minimal number of non-scalar multiplications $r$ admitting $k$-linear maps $A, B : L \to k^r$ and outputs $c_1, \dots, c_r \in L$ such that
$$xy = \sum_{i=1}^r A_i(x) B_i(y)\, c_i \qquad (\forall x, y \in L).$$

This package contains the full manuscript (`MANUSCRIPT.md`, `MANUSCRIPT.tex`, `MANUSCRIPT.pdf`), the Lean 4.37.1 formalization (`FiniteFieldKneserRank/`), and exact-integer verification scripts (`verify.py`, `replay_lean.py`).

### Main Results

1. **Finite-field linear Kneser theorem (Hou–Leung–Xiang) and common-coordinate chain (Theorems 1–2, Lean 4.37.1):** Using a fixed-element Kneser transform followed by coprime base extension to degree $n(n+1)$ and descent via normality of finite field extensions, we formalize for finite fields the linear Kneser theorem of Hou, Leung, and Xiang: $\dim_k(A) + \dim_k(B) \le \dim_k(AB) + \dim_k(H(AB))$ for the actual stabilizer field $H(AB) = \{s \in L : s(AB) \subseteq AB\}$ across every finite field $k$ and every degree $n$ (`FiniteFieldKneserRank.Kneser.actual`, `FiniteFieldKneserRank.Kneser.hlx`). Substituting this bound into the common-coordinate fiber and frame incidence framework yields the all-degree lower-bound chain $\mu_q(n) \ge L'_q(n) \ge L_q(n) \ge N_q(n, n)$ (`FiniteFieldKneserRank.Bounds.both`, `FiniteFieldKneserRank.Codes.necessary`, `FiniteFieldKneserRank.Codes.chain`).
2. **Odd-characteristic three-axis rank inequality and $\mathbb{F}_{5^2}$ sharpness (Theorem 3, Lean 4.37.1):** When $\operatorname{char}(k) \neq 2$ and three codes $A, B, C : L \to k^r$ satisfy $A(x)\cdot B(y) = A(x)\cdot C(y) = B(x)\cdot C(y) = P(xy)$ for a nonzero linear functional $P : L \to k$, we prove $3n + \dim_k(\operatorname{im} A \cap \operatorname{im} B \cap \operatorname{im} C) \le r + d_A + d_B + d_C$ (`FiniteFieldKneserRank.Odd.rank`, `FiniteFieldKneserRank.Odd.unit`). An explicit trilinear realization of $\mathbb{F}_{5^2}/\mathbb{F}_5$ with $r = 4$ and $d_A = d_B = d_C = 1$ attains $r + d_A + d_B + d_C = 7 = 3n + 1$ (`FiniteFieldKneserRank.Odd.Example.{noRoot, singularSelf, tri}`).
3. **Partial-projection shortening bound and genus $g \ge 2$ binary curve $4n - 5$ barrier (Theorems 4–5, Lean 4.37.1 + manuscript):** For an injective map $A : V \to k^r$ whose codewords outside an exceptional subspace $P \subset V$ have weight at least $m = \dim_k V$, shortening away from $P$ yields $(q^s - 1)m \le (r + s - m)(q^s - q^{s-1})$ for $1 \le s \le \operatorname{codim} P$ (`FiniteFieldKneserRank.Partial.{shorten, average, algebraCost}`). For binary curve evaluation of total degree $D \ge 2n + g - 1$ summing separate local-algebra multiplications of arbitrary multiplicity, combining the formalized local-algebra summation (`FiniteFieldKneserRank.CurveCost.{places, cost}`) with a Weil-polynomial and AM–GM proof of `CurveCost.Counts` (Lemma 1) establishes total cost at least $4n - 5$ for every smooth projective geometrically irreducible binary curve of genus $g \ge 2$.
4. **Classification-free Lean 4 proof of asymmetric $\mu_3(6) \ge 13$ and $S(5,6,12)$ cross-check (Theorems 6–7, Lean 4.37.1 + manuscript):** We formalize a purely algebraic proof that every bilinear scheme for $\mathbb{F}_{3^6}/\mathbb{F}_3$—allowing three distinct axes—requires at least $13$ multiplications (`FiniteFieldKneserRank.Ternary.direct13`, `FiniteFieldKneserRank.Ternary.mu36_direct`). The proof shows that a hypothetical $12$-term scheme forces self-duality on two axes, at least three projectively distinct full-support inputs on the first axis, and Frobenius anti-self-adjointness $\beta^{27} = -\beta$ on every ratio $\beta = v/u$, which is incompatible with multiplicativity across three ratios. We also formalize the alternative $S(5,6,12)$ design-packing path (`Ternary.noThree`, `Ternary.mu36`, parameterized by `Ternary.Packing` from Kramer–Mesner 1974) and a kernel-checked 5-cycle orbit enumeration over $4{,}320$ configurations (`Orbit.cycleCheck`, `Orbit.certificate`). Pullagurla proved $\mu_3(6) \ge 13$ (Zenodo `10.5281/zenodo.24528655`) and, with computer assistance, $\mu_3(6) \ge 14$ (Zenodo `10.5281/zenodo.24561056`); Theorem 6 gives a classification-free proof of $\mu_3(6) \ge 13$.

## Formalization Scope

The declarations in Table 1 of `MANUSCRIPT.md` are formalized in Lean 4.37.1 with Mathlib v4.37.1 (tag `v4.37.1`, commit `58f6e1ab`) and depend only on `propext`, `Classical.choice` and `Quot.sound`; `verify.py` checks the finite computations in exact integer arithmetic. Theorem 7 assumes `km : Ternary.Packing`, supplied by Kramer–Mesner; `Odd.Example` checks the finite vector identities, and `verify.py` links them to $\mathbb{F}_{25}$. The Weil-polynomial and AM–GM derivation supplying the `CurveCost.Counts` inequalities (Lemma 1) and the 5-cycle canonical reduction connecting arbitrary $[12, 6, \ge 6]_3$ codes to the $4{,}320$-configuration enumeration in `Orbit.certificate` (Section 5.5) are proved in `MANUSCRIPT.md` / `MANUSCRIPT.pdf`.

## Repository Contents

- `FiniteFieldKneserRank/{Common,Transform,Descent,Kneser,HLX,Bounds,Product,Chain}.lean` — Finite-field linear Kneser theorem (`Kneser.actual`, `Kneser.hlx`) and common-coordinate chain (`Bounds.both`, `Codes.necessary`, `Codes.chain`).
- `FiniteFieldKneserRank/Odd.lean` — Odd-characteristic three-axis rank inequality (`Odd.rank`, `Odd.unit`) and $\mathbb{F}_{5^2}$ sharpness witness (`Odd.Example.{noRoot, singularSelf, tri}`).
- `FiniteFieldKneserRank/{Partial,CurveCost}.lean` — Partial-projection shortening bound (`Partial.{shorten, average, algebraCost}`) and binary curve local-algebra summation (`CurveCost.{places, cost}`).
- `FiniteFieldKneserRank/{WittLink,Rank13,Dual36,Skew36,Direct36,Orbit}.lean` — Classification-free proof of $\mu_3(6) \ge 13$ (`Ternary.{direct13, mu36_direct}`), $S(5,6,12)$ packing link (`Ternary.{witt, singular, noThree, mu36}`), and 5-cycle orbit certificate (`Orbit.{cycleCheck, certificate}`).
- `FiniteFieldKneserRank/Main.lean` — Top-level module printing axioms for all 23 public declarations.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — Pinned Lean 4.37.1 and Mathlib v4.37.1 (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
- `verify.py` — Exact integer verification of the $\mathbb{F}_{16}$ Kneser boundary, $\mathbb{F}_{3^6}$ Frobenius anti-fixed counts, $\mathbb{F}_{5^2}$ $15{,}625$-triple witness, $23$ genus-$2$ Weil polynomials, and $4{,}320$-configuration $S(5,6,12)$ cross-check (Python standard library only).
- `replay_lean.py` — Runs `lake build`, `leanchecker --fresh`, and `lean4export` + `nanoda_bin`.
- `MANUSCRIPT.md`, `MANUSCRIPT.tex`, `MANUSCRIPT.pdf` — Complete manuscript and compiled PDF.
- `SHA256SUMS.txt` — SHA-256 manifest for all files in the archive.

## Reproduction

```bash
# 1. Verify file integrity
sha256sum -c SHA256SUMS.txt

# 2. Exact integer finite-witness check (and negative mutation test)
python3 verify.py
python3 verify.py --force-fail   # exits with status 1

# 3. Build Lean 4.37.1 formalization and replay external kernels
lake build
python3 replay_lean.py
```

`replay_lean.py` builds `FiniteFieldKneserRank.Main`, replays the environment with `leanchecker --fresh`, and exports the 23 public declarations via `lean4export` for checking by `nanoda_bin` with permitted axioms restricted to `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

Code, Lean 4 formalizations, build manifests, and scripts are released under the **MIT License**; `MANUSCRIPT.md`, `MANUSCRIPT.tex`, and `MANUSCRIPT.pdf` are released under **CC BY 4.0** (see `LICENSE`).

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm

## Peer-Review and Authorship Statement

This preprint has not been peer reviewed. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content. Large language models assisted with proof search, Lean 4 formalization, exact-integer checks, and manuscript drafting.
