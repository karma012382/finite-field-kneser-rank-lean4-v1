# Release Notes — Version 1.0.0

**Title:** Finite-Field Linear Kneser Theorem, Common-Coordinate Multiplication Rank Bounds, and a Classification-Free Proof of $\mu_3(6) \ge 13$  
**Author:** Kangsu Kim (KΛRMA Research, ORCID `0009-0003-3133-8151`, `KARMA082@proton.me`)  
**Version:** 1.0.0 · **Date:** 2026-12-30  
**DOI:** https://doi.org/10.5281/zenodo.25780002 (concept DOI: https://doi.org/10.5281/zenodo.25780001) · **Repository:** https://github.com/karma012382/finite-field-kneser-rank-lean4-v1  
**License:** MIT (code and Lean 4 formalization) / CC BY 4.0 (manuscript)

## Summary of Contents

This release packages the manuscript, Lean 4.37.1 formalization (`FiniteFieldKneserRank`), and exact-integer verification suite covering four theorems on bilinear multiplication complexity $\mu_q(n)$ in finite field extensions:

- **Finite-field linear Kneser theorem (Hou–Leung–Xiang) and common-coordinate chain (all $q$, all $n$):** Formally verified in `FiniteFieldKneserRank/{Common,Transform,Descent,Kneser,HLX,Bounds,Product,Chain}.lean` (`Kneser.actual`, `Kneser.hlx`, `Bounds.both`, `Codes.necessary`, `Codes.chain`), formalizing the linear Kneser theorem of Hou, Leung, and Xiang ($\dim_k(A) + \dim_k(B) \le \dim_k(AB) + \dim_k(H(AB))$) via coprime base extension and descent and deriving $\mu_q(n) \ge L'_q(n) \ge L_q(n) \ge N_q(n, n)$.
- **Odd-characteristic three-axis rank inequality and $\mathbb{F}_{5^2}$ sharpness witness:** Formally verified in `FiniteFieldKneserRank/Odd.lean` (`Odd.rank`, `Odd.unit`, `Odd.Example.{noRoot, singularSelf, tri}`), proving $3n + \dim(\operatorname{im} A \cap \operatorname{im} B \cap \operatorname{im} C) \le r + d_A + d_B + d_C$ whenever $\operatorname{char}(k) \neq 2$ and demonstrating sharpness at $3n + 1 = 7$ over $\mathbb{F}_{5^2}$.
- **Partial-projection shortening bound and genus $g \ge 2$ binary curve $4n - 5$ barrier:** Formally verified local-algebra shortening and summation in `FiniteFieldKneserRank/{Partial,CurveCost}.lean` (`Partial.shorten`, `Partial.average`, `Partial.algebraCost`, `CurveCost.places`, `CurveCost.cost`), paired with the Weil-polynomial and AM–GM derivation of `CurveCost.Counts` in the manuscript.
- **Classification-free Lean 4 proof of asymmetric $\mu_3(6) \ge 13$ and $S(5,6,12)$ cross-check:** Formally verified in `FiniteFieldKneserRank/{WittLink,Rank13,Dual36,Skew36,Direct36,Orbit}.lean` (`Ternary.direct13`, `Ternary.mu36_direct` with zero external code or design classification hypotheses via Frobenius anti-self-adjointness $\beta^{27} = -\beta$, alongside the design-packing path `Ternary.noThree`, `Ternary.mu36` and 5-cycle orbit certificate `Orbit.certificate`).
- **Verification tooling:** `verify.py` checks all finite witnesses ($\mathbb{F}_{16}$ Kneser table, $\mathbb{F}_{3^6}$ 27th-power Frobenius counts, $\mathbb{F}_{5^2}$ 15,625 triples, 23 genus-2 Weil polynomials, and 4,320-configuration $S(5,6,12)$ orbit cross-check) in exact integer arithmetic; `replay_lean.py` runs `lake build`, `leanchecker --fresh`, and `lean4export` + `nanoda_bin`.

## Peer-Review and Authorship Statement

This preprint has not been peer reviewed. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content. Large language models assisted with proof search, Lean 4 formalization, exact-integer checks, and manuscript drafting.
