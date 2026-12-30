# Finite-Field Linear Kneser Theorem, Common-Coordinate Multiplication Rank Bounds, and a Classification-Free Proof of $\mu_3(6) \ge 13$

**Kangsu Kim** · KΛRMA Research  
ORCID `0009-0003-3133-8151` · `KARMA082@proton.me` · Version 1.0.0 (2026-12-30) · DOI [10.5281/zenodo.25780002](https://doi.org/10.5281/zenodo.25780002)

---

## Abstract

We formalize in Lean 4.37.1 with Mathlib v4.37.1 four connected results on the bilinear complexity (tensor rank) $\mu_q(n)$ of multiplication in finite field extensions $L/k$ of degree $n = [L:k]$ over $k = \mathbb{F}_q$. First, we formalize for finite fields the linear Kneser theorem of Hou, Leung and Xiang [HouLeungXiang2002], $\dim_k(A) + \dim_k(B) \le \dim_k(AB) + \dim_k(H(AB))$ for the actual stabilizer field $H(AB)$ across all finite fields $k$ and all extension degrees $n$, avoiding finite-field union-of-hyperplanes obstructions through a coprime base extension of degree $n+1$ and descent by normality (Theorem 1). Substituting this bound into the common-coordinate fiber and frame incidence machinery yields the all-degree lower-bound chain $\mu_q(n) \ge L'_q(n) \ge L_q(n) \ge N_q(n, n)$ (Theorem 2). Second, in odd characteristic ($\operatorname{char}(k) \neq 2$), we prove the three-axis rank inequality $3n + \dim_k(\operatorname{im} A \cap \operatorname{im} B \cap \operatorname{im} C) \le r + d_A + d_B + d_C$ and exhibit an explicit trilinear realization of $\mathbb{F}_{5^2}/\mathbb{F}_5$ attaining $3n + 1 = 7$ (Theorem 3). Third, we prove a partial-projection shortening bound for injective linear maps outside an exceptional subspace and apply it to finite-dimensional local algebras of arbitrary multiplicity (Theorem 4); combined with a Weil-polynomial and AM–GM upper bound on degree-$\le 2$ closed points (Lemma 1), this yields a $4n - 5$ evaluation-cost barrier for every smooth projective geometrically irreducible binary curve of genus $g \ge 2$ under separate full local-algebra multiplication (Theorem 5). Fourth, we prove the asymmetric lower bound $\mu_3(6) \ge 13$ purely algebraically inside Lean 4.37.1, using no external code or design classification and no computer search: any hypothetical $12$-term scheme induces self-duality on two axes, at least three projectively distinct full-support inputs on the first axis, and Frobenius anti-self-adjointness $\beta^{27} = -\beta$ on every ratio of full-support inputs, contradicting multiplicativity across three ratios (Theorem 6). We complement this direct proof with a formalized Steiner-system $S(5,6,12)$ design-packing cross-check (Theorem 7).

The declarations in Table 1 are formalized in Lean 4.37.1 with Mathlib v4.37.1 (tag `v4.37.1`, commit `58f6e1ab`) and depend only on `propext`, `Classical.choice` and `Quot.sound`; `verify.py` checks the finite computations in exact integer arithmetic. Theorem 7 assumes `km : Ternary.Packing`, supplied by Kramer–Mesner; `Odd.Example` checks the finite vector identities, and `verify.py` links them to $\mathbb{F}_{25}$. Lemma 1 (the Weil-polynomial and AM–GM derivation of `CurveCost.Counts`) and the $5$-cycle canonical reduction in Section 5.5 are proved in Sections 4–5.

---

## 1. Introduction and Overview

Let $k = \mathbb{F}_q$ be a finite field and let $L/k$ be a field extension of degree $n = [L:k]$. A **bilinear multiplication scheme** of length $r$ for $L/k$ consists of $k$-linear maps $A, B : L \to k^r$ and output vectors $c_1, \dots, c_r \in L$ satisfying
$$xy = \sum_{i=1}^r A_i(x)\, B_i(y)\, c_i \qquad (\forall x, y \in L).$$
The **bilinear complexity** (or tensor rank) $\mu_q(n)$ is the minimal length $r$ of such a scheme. Equivalently, setting $C_i(z) = \operatorname{Tr}_{L/k}(c_i z)$ gives the symmetric-looking trilinear trace identity
$$\sum_{i=1}^r A_i(x)\, B_i(y)\, C_i(z) = \operatorname{Tr}_{L/k}(xyz) \qquad (\forall x, y, z \in L),$$
while allowing the three linear codes $A, B, C : L \to k^r$ to be completely distinct (asymmetric schemes).

The classical linear lower bound $\mu_q(n) \ge 2n - 1$ of Winograd [Winograd1979] is sharp only when $q$ is large relative to $n$. For small base fields, Chudnovsky and Chudnovsky [Chudnovsky1988] initiated evaluation-interpolation constructions on algebraic curves over $\mathbb{F}_q$, which were generalized to asymmetric interpolation and higher-multiplicity local algebras by Randriambololona [Randriambololona2012], Ballet, Bonnecaze, and Tukumuli [BalletBonnecazeTukumuli2016], and Cascudo, Cramer, and Xing [CascudoCramerXing2014]. On the lower-bound side, linear-coding bounds [BrockettDobkin1978] link $\mu_q(n)$ to minimum distance $N_q(n, n)$ and common-coordinate restrictions, where subspace products inside $L$ are controlled by the linear Kneser theorem of Hou, Leung, and Xiang [HouLeungXiang2002] (see also [EliahouLecouvey2009, BachocSerraZemor2018]). For the degree-$6$ ternary extension $\mathbb{F}_{3^6}/\mathbb{F}_3$, Dumas, Lia, and Sheekey [DumasLiaSheekey2026] record the general rank interval $[12, 15]$ in Table 1 and prove in Lemma 9 that the *partially symmetric* rank (requiring $A = B$) is at least $13$ via $[12, 6, 6]_3$ codes. Pullagurla proved $\mu_3(6) \ge 13$ [Pullagurla2026a] and, with computer assistance, $\mu_3(6) \ge 14$ [Pullagurla2026b]; Theorem 6 gives a classification-free proof of $\mu_3(6) \ge 13$.

To our knowledge, this work provides the first Lean 4 formalizations of the all-degree finite-field linear Kneser theorem and common-coordinate rank chain $\mu_q(n) \ge L'_q(n) \ge L_q(n) \ge N_q(n, n)$, the odd-characteristic three-axis rank inequality with sharpness witness, the local-algebra shortening and genus $g \ge 2$ binary curve $4n - 5$ evaluation-cost barrier, and a classification-free, purely algebraic proof of the asymmetric bound $\mu_3(6) \ge 13$ via Frobenius anti-self-adjointness.

### Table 1: Formalization Scope and Declaration Map

| Result / Component | Verification Status | Lean 4.37.1 Declaration / Manuscript Location |
|---|---|---|
| Finite-field linear Kneser theorem (actual stabilizer $H(AB)$) | Lean 4.37.1 | `FiniteFieldKneserRank.Kneser.actual`, `Kneser.hlx` (Theorem 1, Section 2) |
| Common-coordinate fiber & frame bounds; $\mu_q(n) \ge L'_q(n) \ge L_q(n) \ge N_q(n,n)$ | Lean 4.37.1 | `Bounds.both`, `Codes.necessary`, `Codes.chain` (Theorem 2, Section 2) |
| Odd-characteristic three-axis rank inequality $3n + \dim W \le r + \Sigma d$ | Lean 4.37.1 | `Odd.rank`, `Odd.unit` (Theorem 3, Section 3) |
| $\mathbb{F}_{5^2}$ sharpness witness ($r = 4, d_A=d_B=d_C=1, 3n+1 = 7$) | Lean 4.37.1 + `verify.py` | `Odd.Example.{noRoot, singularSelf, tri}` (Theorem 3, Section 3) |
| Partial-projection shortening & binary local-algebra cost | Lean 4.37.1 | `Partial.{shorten, average, algebraCost}` (Theorem 4, Section 4) |
| Weil-polynomial & AM–GM bounds (`CurveCost.Counts` derivation) | Manuscript proof + `verify.py` | Lemma 1 (Section 4.2, 23 genus-2 Weil polynomials) |
| Genus $g \ge 2$ binary curve $4n - 5$ evaluation-cost barrier (given `Counts g`) | Lean 4.37.1 | `CurveCost.{places, cost}` (Theorem 5, Section 4.3) |
| Classification-free purely algebraic asymmetric bound $\mu_3(6) \ge 13$ | Lean 4.37.1 | `Ternary.{direct13, mu36_direct}` (Theorem 6, Section 5.1–5.4) |
| $S(5,6,12)$ design-packing cross-check (takes `km : Ternary.Packing`) | Lean 4.37.1 | `Ternary.{witt, singular, noThree, mu36}` (Theorem 7, Section 5.5) |
| $5$-cycle canonical orbit enumeration ($4{,}320$ configurations, $120$ kept) | Lean 4.37.1 (`decide +kernel`) + manuscript | `Orbit.{cycleCheck, certificate}` + Section 5.5 reduction |

---

## 2. Finite-Field Linear Kneser Theorem and Common-Coordinate Bounds

### 2.1 Stabilizer Fields, Coprime Base Extension, and Descent

Let $k \subseteq L$ be finite fields with $n = [L:k]$. For $k$-subspaces $A, B \subseteq L$, denote by $AB = \operatorname{span}_k\{ab : a \in A,\, b \in B\}$ their $k$-linear product subspace, and define the **actual stabilizer** of a subspace $P \subseteq L$ by
$$H(P) = \{s \in L : sP \subseteq P\}.$$
Because $L$ is finite, left multiplication by any $s \in H(P) \setminus \{0\}$ is an injective—hence surjective—map $P \to P$, so $s^{-1} \in H(P)$ and $H(P)$ is an intermediate field $k \subseteq H(P) \subseteq L$ (`Kneser.stab`).

**Theorem 1 (Hou–Leung–Xiang)** (`FiniteFieldKneserRank.Kneser.actual`, `FiniteFieldKneserRank.Kneser.hlx`). *Let $L/k$ be any finite field extension of degree $n = [L:k]$, and let $A, B \subseteq L$ be $k$-subspaces with $B \neq 0$. Then*
$$\dim_k(A) + \dim_k(B) \le \dim_k(AB) + \dim_k(H(AB)).$$
*Consequently, setting $u = \dim_k(A)$ and $v = \dim_k(B)$, the product dimension satisfies*
$$\dim_k(AB) \ge D_n(u, v) := \min_{e \mid n} e\!\left(\lceil u/e \rceil + \lceil v/e \rceil - 1\right).$$

*Proof outline (formalized in `Transform.lean`, `Descent.lean`, `Kneser.lean`, `HLX.lean`).*
1. **Fixed-element Dyson–Kneser transform (`Kneser.seed`).** Suppose $AB \subseteq P$ and $b \in B \setminus \{0\}$. Among all pairs of $k$-subspaces $(X, Y)$ satisfying $A \subseteq X$, $b \in Y$, $XY \subseteq P$, and $\dim_k X + \dim_k Y \ge \dim_k A + \dim_k B$, choose one maximizing $\dim_k X$. For any $x \in X \setminus \{0\}$, define the bijection $f(y) = x b^{-1} y$. Setting $Z = f(Y)$ and $V = Y \cap f^{-1}(X)$, Grassmann's dimension formula gives $\dim_k(X + Z) + \dim_k V = \dim_k X + \dim_k Y$, while $(X + Z)V \subseteq P$ because $f(w)v = f(v)w$ and $b \in V$. Maximality of $\dim_k X$ forces $f(Y) \subseteq X$, hence $b^{-1}Y \subseteq H(X)$. Since $X \hookrightarrow P$ via $x \mapsto xb$ and $Y \hookrightarrow H(X)$ via $y \mapsto b^{-1}y$ are injective, $\dim_k A + \dim_k B \le \dim_k P + \dim_k H(X)$ and $H(X)Ab \subseteq P$.
2. **Coprime base extension (`Descent.generic`).** Over a finite field $k$, a union of finitely many proper subspaces can cover $B$, preventing a direct choice of a single generic element $b \in B$. To bypass this obstruction completely, let $E/k$ be the finite extension of degree $n(n+1)$ containing both $L$ (degree $n$) and an intermediate field $K/k$ of degree $n+1$. Because $\gcd(n, n+1) = 1$, $K$ and $L$ are linearly disjoint over $k$. Extending scalars via $A' = \operatorname{span}_K(A)$, $B' = \operatorname{span}_K(B)$, $P' = \operatorname{span}_K(P)$ preserves dimensions ($\dim_K A' = \dim_k A$) and satisfies $A'B' \subseteq P'$. Any $k$-basis $(\beta_1, \dots, \beta_{n+1})$ of $K$ is an $L$-basis of $E$; picking a $k$-basis $(v_1, \dots, v_m)$ of $B$ (with $m \le n < n+1$), the single vector $b = \sum_{i=1}^m v_i \beta_i \in B' \setminus \{0\}$ encodes all of $B$: for any $a \in L$, the $\beta_i$-coordinate of $ab \in P'$ is $av_i \in P$ (`Descent.coeff`).
3. **Descent by normality (`Kneser.field_down`, `Kneser.actual`).** Applying `Kneser.seed` to $(A', B', P', b)$ over $E/K$ produces an intermediate field $H$ between $K$ and $E$ of degree $d = [H:K] \mid [E:K] = n$. Since a finite field extension of degree $d$ embeds into both $L$ and $H$, and all embeddings into the normal extension $E/k$ have the same image, there is an intermediate field $D \subseteq L$ with $[D:k] = d$ and $D \subseteq H$. Then $HA'b \subseteq P'$ gives $DAb \subseteq P'$, hence $DAB \subseteq P$ coordinatewise. Taking $P = AB$ yields $D \subseteq H(AB)$ and $\dim_k A + \dim_k B \le \dim_k(AB) + \dim_k H(AB)$.
4. **Stabilizer saturation (`HLX.stabilized`, `HLX.hlx`).** Let $H = H(AB)$ and $e = [H:k] \mid n$. Replacing $A, B$ by their $H$-spans $\tilde{A} = HA$ and $\tilde{B} = HB$ preserves the product ($\tilde{A}\tilde{B} = AB$) and makes $\dim_k \tilde{A} = ie \ge u$, $\dim_k \tilde{B} = je \ge v$. Applying `Kneser.actual` to $\tilde{A}, \tilde{B}$ gives $ie + je \le \dim_k(AB) + e$, whence $\dim_k(AB) \ge D_n(u, v)$. $\square$

*Finite boundary check (`verify.py: width_f16`).* In $\mathbb{F}_{16} = \mathbb{F}_2[x]/(x^4 + x + 1)$, enumerating all $67$ $\mathbb{F}_2$-subspaces and all $4{,}356$ ordered pairs of nonzero subspaces confirms $\dim(AB) + \dim H(AB) \ge \dim A + \dim B$ throughout, with equality in $2{,}051$ pairs and minimum dimensions matching $D_4(u, v)$ across all $16$ pairs $(u, v)$. Taking both factors equal to the $\mathbb{F}_4$ subfield (bitmask `195`, elements $\{0, 1, 6, 7\}$) attains $\dim(AB) = 2 < 3$, confirming that the divisor $e = 2$ cannot be omitted.

### 2.2 Common-Coordinate Constraints and the Chain $\mu_q(n) \ge L'_q(n) \ge L_q(n) \ge N_q(n, n)$

Let $A, B : L \to k^r$ and $C : \operatorname{Fin} r \to L$ form a multiplication scheme `Codes.Decomp A B C`. For any $x \in L \setminus \{0\}$, set $S = \operatorname{supp}(A(x))$, pick any $J \subseteq S$ with $|J| = t$, and put $\delta = A(x)|_J$. Compressing the splitting $L \xrightarrow{B|_S} k^S \xrightarrow{\text{out}} L$ onto the coordinates $J$ (`Common.compress`, `Product.split`) yields
$$\operatorname{rank}(I_J - b\, M_{x^{-1}}\, c) + n \le |S|,$$
where $b = B|_J : L \to k^J$, $c(w) = \sum_{i \in J} \delta_i w_i c_i$, and $M_z$ denotes multiplication by $z \in L$.

Let $B_q(t, h) = \#\{f \in \operatorname{End}_k(k^t) : \operatorname{rank}(I - f) \le h\}$ (`Bounds.ball`) and $F_q(t, a) = \prod_{i=0}^{a-1}(q^t - q^i)$ (`Common.fall`). For any finite subset $X \subseteq L$ on which $A(x)|_J = \delta$ (with all $\delta_i \neq 0$) and $|\operatorname{supp}(A(x))| \le n + h$ for some $h < t$, put $d = t - h > 0$. Setting $U = (\ker b)^\perp$ with respect to the nondegenerate trace form eliminates any separate trace-representation assumption; whenever $X \neq \emptyset$, both $\dim_k U \ge d$ and $\operatorname{rank}(c) \ge d$, and the kernel of $z \mapsto b M_z c$ is $(U \cdot \operatorname{im} c)^\perp$ (`Bounds.traceProd`). Applying Theorem 1 to both fiber counting (`Common.compatibility`) and fixed-frame incidence (`Common.frameBound`) proves:

**Theorem 2** (`FiniteFieldKneserRank.Bounds.both`, `FiniteFieldKneserRank.Codes.necessary`, `FiniteFieldKneserRank.Codes.chain`). *Under the hypotheses above, every bilinear multiplication scheme $(A, B, C)$ for $L/k$ satisfies the minimum-distance condition $|\operatorname{supp}(A(x))| \ge n$ for all $x \neq 0$ (`Codes.Distance A`), together with both common-coordinate inequalities*
$$|X| \le B_q(t, h)\, q^{n - D_n(d, d)}, \qquad |X|\, F_q(d, a) \le F_q(t, a)\, q^{n - D_n(d, a)} \quad (1 \le a \le d).$$
*Denoting by $\mu_q(n)$ the minimal scheme length, $L'_q(n)$ the minimal code length satisfying distance and both inequalities, $L_q(n)$ the minimal length satisfying distance and the first inequality, and $N_q(n, n)$ the minimal length satisfying the distance condition alone, all four minima are attained (using the schoolbook basis expansion `Codes.school`) and satisfy*
$$\mu_q(n) \ge L'_q(n) \ge L_q(n) \ge N_q(n, n).$$
*The inequality $\mu_q(n) \ge N_q(n, n)$ is due to Brockett and Dobkin [BrockettDobkin1978].*

---

## 3. Odd-Characteristic Three-Axis Rank Bound and Sharpness

For a linear code $A : L \to k^r$, define its self-Gram map $G_A : L \to L^*$ by $G_A(x)(t) = A(x) \cdot A(t)$ and its self-rank $d_A = \operatorname{rank}(G_A)$ (`Odd.gram`, `Odd.selfRank`). Say that three codes $A, B, C : L \to k^r$ satisfy the **cross-product condition** `Odd.Cross A B C P` with respect to a nonzero linear functional $P : L \to k$ if
$$A(x)\cdot B(y) = A(x)\cdot C(y) = B(x)\cdot C(y) = P(xy) \qquad (\forall x, y \in L).$$
Whenever $A(1) = B(1) = C(1) = \mathbf{1}$ and $(A(x) * B(y)) \cdot C(z) = P(xyz)$, substituting $1$ into each coordinate produces this condition automatically.

**Theorem 3** (`FiniteFieldKneserRank.Odd.rank`, `FiniteFieldKneserRank.Odd.unit`, `FiniteFieldKneserRank.Odd.Example`). *Let $L/k$ be a finite-dimensional field extension with $\operatorname{char}(k) \neq 2$, and suppose $A, B, C : L \to k^r$ satisfy `Odd.Cross A B C P` for a nonzero functional $P : L \to k$. Put $W = \operatorname{im} A \cap \operatorname{im} B \cap \operatorname{im} C \subseteq k^r$. Then*
$$3n + \dim_k(W) \le r + d_A + d_B + d_C.$$
*In particular, if $A(1) = B(1) = C(1) = \mathbf{1}$, then $3n + 1 \le r + d_A + d_B + d_C$. Moreover, the constant $+1$ is attained: over $k = \mathbb{F}_5$, $L = \mathbb{F}_5[e]/(e^2 - 4e - 3) \cong \mathbb{F}_{5^2}$ ($n = 2$), the length-$4$ codes sending $1 \mapsto (1, 1, 1, 1)$ and $e \mapsto (1,2,3,4), (1,3,4,2), (1,4,2,3)$ realize $(Ax * By)\cdot Cz = P(xyz)$ with $P(a + be) = 4a$, have $d_A = d_B = d_C = 1$, and attain $r + d_A + d_B + d_C = 4 + 3 = 7 = 3n + 1$.*

*Proof outline.* Define $S : L^3 \to k^r$ by $S(x, y, z) = A(x) + B(y) + C(z)$ and $H : L^3 \to \operatorname{im} G_A \times \operatorname{im} G_B \times \operatorname{im} G_C$ by $H(x, y, z) = (G_A x, G_B y, G_C z)$. Every $(x, y, z) \in \ker H$ maps under $S$ into $W^\perp$. If in addition $S(x, y, z) = 0$, taking dot products with $A(t), B(t), C(t)$ and using nondegeneracy of $(u, t) \mapsto P(ut)$ (`Odd.sep`) gives $y + z = x + z = x + y = 0$. Since $2 \neq 0$ in $k$, $x = y = z = 0$ (`Odd.inject`). Thus $S|_{\ker H} : \ker H \hookrightarrow W^\perp$ is injective, so
$$3n - (d_A + d_B + d_C) \le \dim_k(\ker H) \le \dim_k(W^\perp) = r - \dim_k(W),$$
yielding $3n + \dim_k(W) \le r + d_A + d_B + d_C$. For the $\mathbb{F}_{5^2}$ sharpness witness, `Odd.Example.{noRoot, singularSelf, tri}` prove irreducibility of $e^2 - 4e - 3$, orthogonality $v_i \cdot \mathbf{1} = v_i \cdot v_i = 0$ (giving $d_A = d_B = d_C = 1$), and all eight basis triple identities by kernel decision; `verify.py` (`odd_char_f5_2`) additionally verifies all $25^3 = 15{,}625$ triples in exact integer arithmetic. $\square$

---

## 4. Partial-Projection Shortening and Genus $g \ge 2$ Binary Curve Cost Barrier

### 4.1 General Partial-Projection Shortening Bound

**Theorem 4** (`FiniteFieldKneserRank.Partial.shorten`, `Partial.average`, `Partial.algebraCost`). *Let $k = \mathbb{F}_q$, let $V$ be an $m$-dimensional $k$-vector space, let $P \subset V$ be a subspace, and let $A : V \to k^r$ be an injective $k$-linear map such that $\operatorname{wt}(A(x)) \ge m$ for all $x \in V \setminus P$. Then for every integer $s$ with $1 \le s \le \operatorname{codim}_k(P)$,*
$$(q^s - 1)\, m \le (r + s - m)\,(q^s - q^{s-1}).$$
*In particular, for any finite-dimensional unital $\mathbb{F}_2$-algebra $R$ with a subspace $P \subset R$ such that every $x \in R \setminus P$ is a unit, every bilinear multiplication scheme of length $r$ for $R$ satisfies:*
- *if $\operatorname{codim}_{\mathbb{F}_2}(P) \ge 1$, then $2 \dim_{\mathbb{F}_2}(R) \le r + 1$;*
- *if $\operatorname{codim}_{\mathbb{F}_2}(P) \ge 2$, then $5 \dim_{\mathbb{F}_2}(R) \le 2r + 4$.*

*Proof outline.* Start with $U = V$ and inductively shorten by replacing $U$ with $U \cap \ker(A_i)$ for a coordinate $i$ where $A_i(x) \neq 0$, choosing $x \in (U \cap P) \setminus \{0\}$ whenever $U \cap P \neq 0$ and any $x \in U \setminus \{0\}$ otherwise (`Partial.shorten`). Each step reduces $\dim U$ by $1$, removes at least one active coordinate, and decreases $\dim(U \cap P)$ by $1$ while positive. Stopping at $\dim W = s$ produces $W \cap P = \{0\}$ with at most $r + s - m$ active coordinates (`Partial.select`). Double counting nonzero pairs $(x, i) \in (W \setminus \{0\}) \times \operatorname{active}(A, W)$ with $A_i(x) \neq 0$ gives $(q^s - 1)m \le |\operatorname{active}(A, W)|(q^s - q^{s-1})$ (`Partial.average`). For a unital $\mathbb{F}_2$-algebra $R$, evaluating $y = 1$ shows $A$ is injective, and for any unit $x \notin P$, $B|_{\operatorname{supp}(A(x))}$ is injective, so $\operatorname{wt}(A(x)) \ge \dim_{\mathbb{F}_2} R$ (`Partial.algebraCost`). Setting $s = 1$ gives $2m \le r + 1$; setting $q = 2, s = 2$ gives $5m \le 2r + 4$. $\square$

For a local Artinian algebra $R_i = \mathcal{O}_{Q_i}/\mathfrak{m}_{Q_i}^{u_i}$ of a closed point $Q_i$ of degree $j_i$ and multiplicity $u_i$ over $\mathbb{F}_2$, we have $m_i = \dim_{\mathbb{F}_2} R_i = j_i u_i$ and $\operatorname{codim}_{\mathbb{F}_2}(\mathfrak{m}_{Q_i}/\mathfrak{m}_{Q_i}^{u_i}) = j_i$. By Theorem 4:
- if $j_i \le 2$, then $r_i \ge 2m_i - 1$ (saving at most $1$ relative to $2m_i$);
- if $j_i \ge 3$, then $m_i \ge 3$ and $5m_i \le 2r_i + 4$, which forces $r_i \ge 2m_i$ (no saving).

### 4.2 Weil-Polynomial and AM–GM Point Bound

Let $C/\mathbb{F}_2$ be a smooth projective geometrically irreducible curve of genus $g \ge 2$, let $N_j = \#C(\mathbb{F}_{2^j})$, and let $B_j$ be the number of closed points of degree $j$ on $C$.

**Lemma 1** (Weil-polynomial and AM–GM derivation of `CurveCost.Counts`). *For every smooth projective geometrically irreducible curve $C/\mathbb{F}_2$ of genus $g \ge 2$, let $t \in \mathbb{N}$ be the number of roots outside $\{0, -1\}$ of the real Frobenius trace polynomial $h(x) = \prod_{i=1}^g (x - t_i) \in \mathbb{Z}[x]$. Then the counts $(N_1, N_2, N_3, N_4, t)$ satisfy all four fields of `CurveCost.Counts g`:*
1. $N_1 \le N_3$ and $N_2 \le N_4$;
2. $2(N_1 + N_2) + t \le 16 + 8g$;
3. *if $t = 0$, there exists $b \in \mathbb{N}$ such that $N_1 = 3 + b$, $N_2 + b = 5 + 4g$, $N_3 + 5b = 9$, and $N_4 + 8g = 17 + 7b$.*

*Consequently, $B_1 + B_2 = (N_1 + N_2)/2 \le 3 + 2g$.*

*Proof.* By the Weil conjectures [Stichtenoth2009, Howe2021], the Frobenius eigenvalues on $H^1$ pair into conjugates $\alpha_i, \bar\alpha_i$ ($i = 1, \dots, g$) with $\alpha_i \bar\alpha_i = 2$, and $t_i = \alpha_i + \bar\alpha_i \in [-2\sqrt{2}, 2\sqrt{2}]$ are the roots of a monic polynomial $h(x) = \prod_{i=1}^g (x - t_i) \in \mathbb{Z}[x]$. Since $N_j = 2^j + 1 - \sum_{i=1}^g (\alpha_i^j + \bar\alpha_i^j)$ and $\alpha_i^2 + \bar\alpha_i^2 = t_i^2 - 4$, we obtain
$$N_1 = 3 - \sum_{i=1}^g t_i, \qquad N_2 = 5 + 4g - \sum_{i=1}^g t_i^2, \qquad N_1 + N_2 = 8 + 4g - \sum_{i=1}^g (t_i^2 + t_i).$$
Let $I = \{i : t_i \notin \{0, -1\}\}$ and $t = |I|$. Factoring out the integer roots $0$ and $-1$ from $h \in \mathbb{Z}[x]$ leaves a monic polynomial $\tilde{h}(x) = \prod_{i \in I}(x - t_i) \in \mathbb{Z}[x]$ with $\tilde{h}(0), \tilde{h}(-1) \in \mathbb{Z} \setminus \{0\}$. Hence $\prod_{i \in I} t_i^2 \ge 1$ and $\prod_{i \in I} (t_i + 1)^2 \ge 1$. If $t > 0$, AM–GM yields $\sum_{i \in I} t_i^2 \ge t$ and $\sum_{i \in I} (t_i + 1)^2 \ge t$; adding both gives
$$2 \sum_{i=1}^g (t_i^2 + t_i) = 2 \sum_{i \in I} (t_i^2 + t_i) = \sum_{i \in I}\bigl(t_i^2 + (t_i + 1)^2 - 1\bigr) \ge 2t - t = t.$$
This holds trivially when $t = 0$ as well, yielding $2(N_1 + N_2) + t = 16 + 8g - \bigl(2\sum (t_i^2 + t_i) - t\bigr) \le 16 + 8g$.

When $t = 0$, every $t_i \in \{0, -1\}$. Let $b$ be the multiplicity of $-1$ and $g - b$ that of $0$. Using the power-sum recurrence $p_0 = 2, p_1(x) = x, p_k(x) = x p_{k-1}(x) - 2 p_{k-2}(x)$, we have $(p_1, p_2, p_3, p_4)(0) = (0, -4, 0, 8)$ and $(p_1, p_2, p_3, p_4)(-1) = (-1, -3, 5, 1)$. Summing gives $S_1 = -b$, $S_2 = -4g + b$, $S_3 = 5b$, and $S_4 = 8g - 7b$, hence $N_1 = 3 + b$, $N_2 = 5 + 4g - b$, $N_3 = 9 - 5b$, and $N_4 = 17 - 8g + 7b$. Finally, $N_1 \le N_3$ and $N_2 \le N_4$ follow from $\mathbb{F}_2 \subset \mathbb{F}_8$ and $\mathbb{F}_4 \subset \mathbb{F}_{16}$. If $t = 0$, then $3 + b \le 9 - 5b \implies b \le 1$, whereas $5 + 4g - b \le 17 - 8g + 7b \implies 12g \le 12 + 8b \le 20$, contradicting $g \ge 2$. Hence $t \ge 1$, so $2(N_1 + N_2) \le 15 + 8g$ and $B_1 + B_2 = (N_1 + N_2)/2 \le 3 + 2g$. $\square$

### 4.3 The $4n - 5$ Evaluation-Cost Barrier

**Theorem 5** (`FiniteFieldKneserRank.CurveCost.places`, `FiniteFieldKneserRank.CurveCost.cost`). *Let $g \ge 2$, let `N : CurveCost.Counts g`, and let $S$ be a finite set of places carrying finite-dimensional unital $\mathbb{F}_2$-algebras $R_i$ with proper subspaces $P_i \subsetneq R_i$ such that every $x \in R_i \setminus P_i$ is a unit and each $R_i$ is multiplied separately by a bilinear scheme of length $r_i$. Suppose the number of low-codimension places `small S P = {i ∈ S | dim R_i ≤ dim P_i + 2}` satisfies $2\,|\text{small}(S, P)| \le N_1 + N_2$ (as holds when distinct places appear at most once in $S$, absorbing multiplicities into $R_i$), and the total evaluation degree satisfies $D = \sum_{i \in S} \dim_{\mathbb{F}_2}(R_i) \ge 2n + g - 1$. Then*
$$\sum_{i \in S} r_i \ge 4n - 5.$$

*Proof.* By `CurveCost.places`, $2s \le N_1 + N_2$ forces $s \le 3 + 2g$. Applying Theorem 4 (`Partial.algebraCost`) at each $i \in S$ gives $2 \dim_{\mathbb{F}_2}(R_i) \le r_i + \mathbf{1}_{i \in \text{small}(S, P)}$. Summing over $S$ yields
$$4n + 2g - 2 \le 2D = 2 \sum_{i \in S} \dim_{\mathbb{F}_2}(R_i) \le \sum_{i \in S} r_i + |\text{small}(S, P)| \le \sum_{i \in S} r_i + 3 + 2g,$$
whence $\sum_{i \in S} r_i \ge 4n - 5$. $\square$

*Genus-2 numerical verification (`verify.py: genus2_weil_dp`).* Enumerating all integer pairs $(T, C) = (t_1 + t_2, t_1 t_2)$ satisfying $|T| \le 5, |C| \le 8, T^2 \ge 4C, (8+C)^2 \ge 8T^2$ and nonnegative integer closed-point counts $B_1, \dots, B_8$ leaves $23$ admissible Weil polynomials with $\max(B_1 + B_2) = 7$. Dynamic programming with simple place costs $(1, 3, 6, 9, 13, 15, 22, 24)$ and multiplicity factors $2u - 1$ ($u \in \{1, 2, 3\}$) gives minimal evaluation costs $31, 35, 39, 44$ for $n = 9, 10, 11, 12$, matching or exceeding $4n - 5 = 31, 35, 39, 43$. Surpassing this barrier requires breaking one of its hypotheses: lowering $D$, multiplying only a proper quotient/projection of local algebras, or sharing bilinear terms across distinct places.

---

## 5. Classification-Free Pure Lean 4 Proof of Asymmetric $\mu_3(6) \ge 13$

Throughout this section, let $F = \mathbb{F}_3 = \mathbb{Z}/3\mathbb{Z}$ and let $L/F$ be any field extension of degree $6$ ($|L| = 729$). Assume for contradiction that $L/F$ admits a (possibly asymmetric) bilinear multiplication scheme of length $r \le 12$. Zero-padding to length $12$ and setting $W_i(z) = \operatorname{Tr}_{L/F}(c_i z)$ yields three linear codes $A, B, C : L \to F^{12}$ satisfying
$$\sum_{i=1}^{12} A_i(x)\, B_i(y)\, C_i(z) = \operatorname{Tr}_{L/F}(xyz) \qquad (\forall x, y, z \in L).$$

### 5.1 Support Intersections, Weight Dichotomy, and $S(5, 6, 12)$

Nondegeneracy of the trace form implies that for any two nonzero elements of $L$, the corresponding codewords on any pair of axes share at least one nonzero coordinate (`Ternary.Hits`). Consequently, restricting any axis $B$ to the support $S = \operatorname{supp}(A(x))$ of a nonzero codeword of another axis is injective (`Ternary.proj_inj`), so every nonzero codeword on all three axes has Hamming weight at least $6$ (`Ternary.dist`).

For any linearly independent $x, y \in L$, the four codewords $Ax, Ay, A(x+y), A(x-y)$ represent the four points of $\mathbb{P}^1(\mathbb{F}_3)$, so at every coordinate at most three of the four are nonzero (`Ternary.four`). If $Ax$ and $Ay$ share $t$ common zeros, summing their four weights yields $\operatorname{wt}(Ax) + 18 \le 3(12 - t)$ (`Ternary.pencil`). In particular:
- **Weight dichotomy (`Ternary.small`):** Any nonzero codeword $Ax$ of weight $\le 8$ has at least $4$ zeros; the subspace vanishing on $4$ chosen zeros has dimension $\ge 2$, supplying a linearly independent companion $y$ and forcing $\operatorname{wt}(Ax) = 6$.
- **Steiner system (`Ternary.witt`):** Any $5$ coordinates define a kernel of dimension $\ge 1$, and by `pencil` ($t = 5 \implies 6 + 18 \le 21$, impossible) its dimension is exactly $1$. Its nonzero codewords have weight $6$, so the family of $6$-element zero sets of weight-$6$ codewords forms a Steiner system $S(5, 6, 12)$.

### 5.2 Singularity on Minimal Supports and Self-Duality

Over $\mathbb{F}_3$, $a^2 = 1$ for $a \neq 0$, so $w \cdot w \equiv \operatorname{wt}(w) \pmod 3$. Hence every codeword of weight $\le 8$ satisfies $A(x) \cdot A(x) = 0$ (`Ternary.normZero`).

- **Self-duality (`Dual36.dual`):** If a $[12, 6, \ge 6]_3$ code $B$ is injective on a $6$-element subset $S$, let $z_i \in L$ ($i \in S$) be the preimages of the standard basis vectors of $F^S$. Each $B(z_i)$ has weight $\le 7$ and each $B(z_i + z_j)$ has weight $\le 8$, so by the weight dichotomy all have weight $0$ or $6$ and thus zero self-dot product. Polarizing $B(z_i + z_j) \cdot B(z_i + z_j) = 0$ yields $B(z_i) \cdot B(z_j) = 0$ for all $i, j \in S$. Thus $\operatorname{im} B \subseteq (\operatorname{im} B)^\perp$, and equality holds by dimension ($6 = 12 - 6$).
- **Singularity on its own minimal support (`Rank13.singular`):** If $A$ were injective on $S = \operatorname{supp}(A(x))$ for a weight-$6$ codeword $A(x)$, the same preimage basis $(z_i)_{i \in S}$ would give $A(x) \cdot A(z_i) = 0$, contradicting $A(x) \cdot A(z_i) = A_i(x) \neq 0$.

### 5.3 Three Full-Support Lines and Frobenius Anti-Self-Adjointness

Call $u \in L$ a **full-support input** of $A$ (`Dual36.Full A u`) if $A_i(u) \neq 0$ for all $12$ coordinates $i$.

1. **At least three projectively distinct full-support inputs (`Dual36.notCover`):** Pick $x \neq 0$ with $\operatorname{wt}(Ax) = 6$. By `Rank13.singular`, there exists $y \neq 0$ vanishing on $\operatorname{supp}(Ax)$, whose support must be the exact complement $\operatorname{supp}(Ax)^c$. Thus $u = x + y$ and $v = x - y$ are projectively distinct full-support inputs. Choosing $i \in \operatorname{supp}(Ax)$ and $j \in \operatorname{zeros}(Ax)$, the $S(5,6,12)$ property gives a weight-$6$ codeword $Az$ vanishing at both $i$ and $j$, so $z \notin \operatorname{span}_F\{x, y\}$. Let $t$ be the complementary-support mate of $z$; since $2z = (z + t) + (z - t) \notin \operatorname{span}_F\{x, y\}$, at least one of $z + t, z - t$ yields a third projectively distinct full-support input $w$. This also rules out any zero column, forcing $r = 12$ (`Direct36.direct13`).
2. **Self-duality of $B$ and $C$:** Picking any weight-$6$ support $S$ of $A$, `Ternary.Hits` ensures both $B|_S$ and $C|_S$ are injective, so both $B$ and $C$ are self-dual by `Dual36.dual`.
3. **Anti-self-adjoint bilinear form (`Skew36.Qnonzero`, `Direct36.ratio`):** For any two projectively distinct full-support inputs $u, v$ of $A$, set $\beta = v/u \in L^\times$ and define the symmetric bilinear form
   $$Q(x, y) = (A(u) * B(x)) \cdot (A(v) * B(y)).$$
   - *$Q \neq 0$ (`Skew36.Qnonzero`):* If $Q \equiv 0$, then $A(u) * A(v) * B(1) \in (\operatorname{im} B)^\perp = \operatorname{im} B$, so $A(u) * A(v) * B(1) = B(z)$ for some $z \in L$. On $\operatorname{supp}(A(u - v))$, $A_i(u) = -A_i(v) \in \{\pm 1\}$ gives $A_i(u)A_i(v) = -1$ and hence $B_i(z + 1) = 0$; by `Hits A B` this forces $z = -1$. On $\operatorname{supp}(A(u + v))$, $A_i(u)A_i(v) = 1$ gives $B_i(z - 1) = 0$, forcing $z = 1$, contradicting $2 \neq 0$ in $L$.
   - *Anti-self-adjointness:* For every $x, z \in L$, $(A(u)*B(\beta x) - A(v)*B(x)) \cdot C(z) = \operatorname{Tr}(u\beta xz - vxz) = 0$, so $A(u)*B(\beta x) - A(v)*B(x) \in (\operatorname{im} C)^\perp = \operatorname{im} C$. Self-duality of $C$ makes any two such difference vectors orthogonal:
     $$0 = (A(u)*B(\beta x) - A(v)*B(x)) \cdot (A(u)*B(\beta y) - A(v)*B(y)).$$
     Because $A_i(u)^2 = A_i(v)^2 = 1$ for all $i$ and $B$ is self-dual, both diagonal terms vanish, leaving
     $$Q(\beta x, y) = -Q(x, \beta y) \qquad (\forall x, y \in L).$$
4. **The $27$-th power Frobenius lock (`Skew36.antiFrob`):** Anti-self-adjointness passes to every odd power $\beta^m$ (`Skew36.skewPower`) and to sums, so $g = \beta^{27} + \beta$ is anti-self-adjoint for $Q$. Since $|L| = 729$ and $\operatorname{char}(L) = 3$, $g^{27} = \beta^{729} + \beta^{27} = \beta + \beta^{27} = g$. If $g \neq 0$, then $(g^{13})^2 = g^{26} = 1$, so $g^{13} = \pm 1$. Because $13$ is odd, $\pm 1$ is anti-self-adjoint for the nonzero form $Q$, forcing $2Q = 0$, a contradiction. Thus **$\beta^{27} = -\beta$**.

### 5.4 Main Asymmetric Lower Bound

**Theorem 6** (`FiniteFieldKneserRank.Ternary.direct13`, `FiniteFieldKneserRank.Ternary.mu36_direct`). *For every degree-$6$ field extension $L/\mathbb{F}_3$ and every (possibly asymmetric) bilinear multiplication scheme $(U, V, c)$ of length $r$ for $L/\mathbb{F}_3$, one has $r \ge 13$. Hence*
$$\mu_3(6) \ge 13.$$

*Proof.* Apply Section 5.3 to three projectively distinct full-support inputs $u, v, w$ of $A$. Then $(v/u)^{27} = -(v/u)$, $(u/w)^{27} = -(u/w)$, and $(v/w)^{27} = -(v/w)$. Multiplying the first two gives $(v/w)^{27} = +(v/w)$, contradicting $(v/w)^{27} = -(v/w)$ since $v/w \neq 0$ and $\operatorname{char}(L) = 3$. $\square$

*Finite check (`verify.py: skew_f3_6`).* In $\mathbb{F}_{3^6} = \mathbb{F}_3[X]/(X^6 + X + 2)$, exact enumeration of all $728$ nonzero powers confirms $26$ anti-fixed elements ($z^{27} = -z$), $26$ fixed elements ($z^{27} = z$), and all $676$ ordered products of anti-fixed elements are fixed.

### 5.5 Alternative $S(5, 6, 12)$ Design-Packing Cross-Check and Orbit Certificate

For any pair of axes in a $12$-term trilinear trace scheme, `Rank13.apart` proves that their $S(5, 6, 12)$ zero-set designs are disjoint: if $A$ and $B$ shared a weight-$6$ support $S$, `proj_inj` would make $B|_S$ injective, contradicting `Rank13.singular`. Hence a $12$-term scheme produces three pairwise disjoint Steiner systems $S(5, 6, 12)$ on $12$ points. By Kramer and Mesner [KramerMesner1974, Result (i)], at most two pairwise disjoint $S(5, 6, 12)$ exist on a $12$-element set.

**Theorem 7** (`FiniteFieldKneserRank.Ternary.noThree`, `Ternary.mu36`, `Orbit.certificate`). *Parameterized by the external design-packing proposition `km : Ternary.Packing`, no three pairwise hitting $[12, 6, \ge 6]_3$ codes exist (`Ternary.noThree`), yielding an alternative proof of $\mu_3(6) \ge 13$ (`Ternary.mu36`) that applies more generally to any $6 \times 6 \times 6$ trilinear tensor over $\mathbb{F}_3$ whose contractions by any two nonzero vectors are nonzero. Separately, in `FiniteFieldKneserRank/Orbit.lean`, `Orbit.cycleCheck` and `Orbit.certificate` prove by kernel reduction (`decide +kernel`) that among the $4{,}320$ configurations generated by the $6$ complement-paired $5$-cycle canonical representatives `[236, 242, 348, 369, 410, 425]` and all $6! = 720$ right-column permutations, exactly $120$ are disjoint from the base design and every pair among those $120$ shares at least one common block.*

*Canonical reduction to $4{,}320$ configurations (manuscript argument).* Given three $[12, 6, \ge 6]_3$ codes, pick any $5$ coordinates; each code forbids exactly one remaining coordinate as a sixth information coordinate (its unique $S(5,6,12)$ completion), leaving at least $7 - 3 = 4$ choices for a common $6$-element information set. Writing each generator matrix as $[I_6 \mid M]$:
1. Each generator row has weight $\le 7$, hence weight $6$, so each row of $M$ has one $0$ and five entries in $\{\pm 1\}$; the sum and difference of any two rows have weight $\le 8$, hence weight $6$ ($M$-weights $4$).
2. Two rows sharing the same zero column in $M$ would have sum-plus-difference $M$-weight $\le 5$, impossible; permuting right columns puts zeros on the diagonal.
3. Scaling row $0$, column $0$, and compensating left signs makes row $0$ and column $0$ all $+1$ off-diagonal. Comparing row $i > 0$ with row $0$ forces exactly two $+1$ entries among the remaining four interior positions, and pairwise comparison forces $M_{ij} = M_{ji}$ for $1 \le i, j \le 5$.
4. Thus the interior $+1$ positions form a $2$-regular simple graph on $5$ vertices (a $5$-cycle, $12$ labeled cycles). Simultaneous sign negation of rows $1..5$ and column $0$ complements the $5$-cycle, pairing the $12$ cycles into $6$ representatives (`[236, 242, 348, 369, 410, 425]`).
5. Fixing the first code at the first representative leaves $6 \times 6! = 4{,}320$ configurations for any other code.

The normalization steps (1)–(5) linking an arbitrary $[12, 6, \ge 6]_3$ code to the bit-encoded $4{,}320$ configurations are proved in prose above; `Orbit.certificate` certifies the finite enumeration (`120` disjoint configurations, all $7{,}140$ pairs overlapping; `verify.py: s5612_orbit_crosscheck` confirms minimum overlap $12$).

The upper bound $\mu_3(6) \le 15$ is known [DumasLiaSheekey2026, Table 1].

---

## 6. Verification and Reproducibility

All Lean 4 proofs live in `FiniteFieldKneserRank/` and target `leanprover/lean4:v4.37.1` with Mathlib pinned to tag `v4.37.1` (commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). Running `python3 replay_lean.py` executes:
1. `lake build` with `-DwarningAsError=true` (zero warnings and complete proof terms);
2. `leanchecker --fresh -v FiniteFieldKneserRank.Main`;
3. `lean4export` exporting all $23$ public declarations into `nanoda_bin` with permitted axioms restricted strictly to `propext`, `Classical.choice`, and `Quot.sound`.

Running `python3 verify.py` executes all five exact-integer finite computations (`width_f16`, `skew_f3_6`, `odd_char_f5_2`, `genus2_weil_dp`, `s5612_orbit_crosscheck`) using only the Python standard library with zero floating-point operations, exiting with status `0` (and status `1` under `--force-fail`).

---

## References

- **[BachocSerraZemor2018]** C. Bachoc, O. Serra, and G. Zémor, *Revisiting Kneser's theorem for field extensions*, Combinatorica **38** (2018), no. 4, 759–777 (arXiv:1510.01354).
- **[BalletBonnecazeTukumuli2016]** S. Ballet, A. Bonnecaze, and M. Tukumuli, *On the construction of elliptic Chudnovsky-type algorithms for multiplication in large extensions of finite fields*, Journal of Algebra and Its Applications **15** (2016), no. 1, 1650005.
- **[BrockettDobkin1978]** R. W. Brockett and D. Dobkin, *On the optimal evaluation of a set of bilinear forms*, Linear Algebra and Its Applications **19** (1978), no. 3, 207–235.
- **[CascudoCramerXing2014]** I. Cascudo, R. Cramer, and C. Xing, *Torsion limits and Riemann–Roch systems for function fields and applications*, IEEE Transactions on Information Theory **60** (2014), no. 7, 3871–3888.
- **[Chudnovsky1988]** D. V. Chudnovsky and G. V. Chudnovsky, *Algebraic complexities and algebraic curves over finite fields*, Journal of Complexity **4** (1988), no. 4, 285–316.
- **[DumasLiaSheekey2026]** J.-G. Dumas, S. Lia, and J. Sheekey, *Computational explorations on semifields*, arXiv:2602.09577 (2026).
- **[EliahouLecouvey2009]** S. Eliahou and C. Lecouvey, *On linear versions of some addition theorems*, Linear and Multilinear Algebra **57** (2009), no. 8, 759–775.
- **[HouLeungXiang2002]** X.-d. Hou, K. H. Leung, and Q. Xiang, *A generalization of an addition theorem of Kneser*, Journal of Number Theory **97** (2002), no. 1, 1–9.
- **[Howe2021]** E. W. Howe, *Deducing information about curves over finite fields from their Weil polynomials*, arXiv:2110.04221 (2021).
- **[KramerMesner1974]** E. S. Kramer and D. M. Mesner, *Intersections among Steiner systems*, Journal of Combinatorial Theory, Series A **16** (1974), no. 3, 273–285.
- **[Pullagurla2026a]** A. R. Pullagurla, *Lower bounds for the tensor rank of multiplication in $\mathrm{GF}(2^8)$, $\mathrm{GF}(3^6)$ and $\mathrm{GF}(4^6)$*, Zenodo, DOI `10.5281/zenodo.24528655` (2026).
- **[Pullagurla2026b]** A. R. Pullagurla, *Every six-dimensional division algebra over $\mathbb{F}_3$ has bilinear rank at least 14*, Zenodo, DOI `10.5281/zenodo.24561056` (2026).
- **[Randriambololona2012]** H. Randriambololona, *Bilinear complexity of algebras and the Chudnovsky–Chudnovsky interpolation method*, Journal of Complexity **28** (2012), no. 4, 489–517 (arXiv:1107.0336).
- **[Stichtenoth2009]** H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics **254**, Springer, 2009.
- **[Winograd1979]** S. Winograd, *On multiplication in algebraic extension fields*, Theoretical Computer Science **8** (1979), no. 3, 359–377.

---

## Peer-Review and Authorship Statement

This preprint has not been peer reviewed. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content. Large language models assisted with proof search, Lean 4 formalization, exact-integer checks, and manuscript drafting.
