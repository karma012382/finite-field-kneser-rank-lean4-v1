#!/usr/bin/env python3
"""Exact integer verification of all finite witnesses and computational checks
in 'Finite-Field Linear Kneser Theorem, Common-Coordinate Multiplication Rank
Bounds, and a Classification-Free Proof of mu_3(6) >= 13'.

Uses only the Python standard library and exact integer arithmetic (no floats).
Run with `--force-fail` to test the negative mutation check (expected exit code 1).
"""

from __future__ import annotations

import itertools
import sys
from typing import List, Sequence


def gf16_mul(a: int, b: int) -> int:
    """Multiply elements of F_16 = F_2[x]/(x^4 + x + 1), modulus 0b10011 = 19."""
    res = 0
    x, y = a, b
    while y:
        if y & 1:
            res ^= x
        x <<= 1
        if x & 16:
            x ^= 19
        y >>= 1
    return res


def check_width_f16(flip: bool) -> None:
    """Exhaustive check of F_16 subspace products, actual stabilizers, and D_4."""
    prodt = [[gf16_mul(a, b) for b in range(16)] for a in range(16)]
    for a in range(1, 16):
        for b in range(1, 16):
            assert prodt[a][b] != 0

    # Generate all 67 F_2-subspaces of F_16 as 16-bit masks.
    masks = [1]
    dims = [0]
    known = {1: 0}
    i = 0
    while i < len(masks):
        m = masks[i]
        d = dims[i]
        for v in range(1, 16):
            if not (m & (1 << v)):
                enlarged = m
                for w in range(16):
                    if m & (1 << w):
                        enlarged |= 1 << (w ^ v)
                if enlarged not in known:
                    known[enlarged] = len(masks)
                    masks.append(enlarged)
                    dims.append(d + 1)
        i += 1
    assert len(masks) == 67

    min_dim = [[5] * 4 for _ in range(4)]
    eq_cases = 0
    tests = 0
    subfield_witness = 0

    # Precompute bit-lists of nonzero elements for each subspace.
    elems = [[x for x in range(1, 16) if masks[u] & (1 << x)] for u in range(67)]

    for u in range(1, 67):
        eu = elems[u]
        du = dims[u]
        for t in range(1, 67):
            et = elems[t]
            dt = dims[t]
            msk = 1
            for x in eu:
                row = prodt[x]
                for y in et:
                    p = row[y]
                    if not (msk & (1 << p)):
                        last = msk
                        for v2 in range(16):
                            if last & (1 << v2):
                                msk |= 1 << (v2 ^ p)
            stab = 0
            for s in range(16):
                row_s = prodt[s]
                ok = True
                for z1 in range(16):
                    if (msk & (1 << z1)) and not (msk & (1 << row_s[z1])):
                        ok = False
                        break
                if ok:
                    stab |= 1 << s
            assert stab in known and known[stab] > 0
            assert msk in known and known[msk] > 0
            e = dims[known[stab]]
            dimp = dims[known[msk]]
            assert 4 % e == 0
            assert dimp + e >= du + dt
            if dimp + e == du + dt:
                eq_cases += 1
            if dimp < min_dim[du - 1][dt - 1]:
                min_dim[du - 1][dt - 1] = dimp
            if masks[u] == stab and masks[t] == stab and e == 2:
                assert dimp == 2
                subfield_witness = stab
            tests += 1

    for a1 in range(1, 5):
        for b1 in range(1, 5):
            w_val = min(
                d * ((a1 + d - 1) // d + (b1 + d - 1) // d - 1)
                for d in (1, 2, 4)
            )
            assert w_val == min_dim[a1 - 1][b1 - 1]

    expected_eq = 2052 if flip else 2051
    assert tests == 4356
    assert eq_cases == expected_eq
    assert subfield_witness == 195
    print(f"width_f16: subspaces=67, pairs={tests}, equalities={eq_cases}, subfield_mask={subfield_witness}")


def check_skew_f3_6() -> None:
    """Verify the 27th-power Frobenius anti-fixed structure in F_{3^6} = F_3[X]/(X^6+X+2)."""
    # Multiplication by X modulo X^6 + X + 2 = 0 (so X^6 = 2X + 1 = 1 + 2X).
    powers: List[int] = [0] * 728
    logs = [0] * 729
    cur = 1
    for i in range(728):
        assert cur > 0 and logs[cur] == 0
        logs[cur] = i + 1
        powers[i] = cur
        hi = cur // 243
        cur = hi + 3 * ((cur % 3 + 3 - hi) % 3) + 9 * ((cur // 3) % 81)
    assert cur == 1 and powers[364] == 2

    anti: List[int] = []
    fixed = 0
    for e in range(728):
        z = powers[e]
        f = powers[(27 * e) % 728]
        assert powers[(729 * e) % 728] == z
        g = 0
        p3 = 1
        for _ in range(6):
            g += p3 * (((z // p3) + (f // p3)) % 3)
            p3 *= 3
        if g == 0:
            assert f == powers[(e + 364) % 728]
            anti.append(e)
        else:
            ex = logs[g] - 1
            assert ex >= 0 and powers[(27 * ex) % 728] == g
            sg = powers[(13 * ex) % 728]
            assert sg in (1, 2)
        if f == z:
            fixed += 1

    assert len(anti) == 26 and fixed == 26
    pairs = 0
    for a in anti:
        for b in anti:
            prod = (a + b) % 728
            assert powers[prod] == powers[(27 * prod) % 728]
            assert powers[prod] != powers[(27 * prod + 364) % 728]
            pairs += 1
    assert pairs == 676
    print(f"skew_f3_6: order=728, anti_fixed={len(anti)}, fixed={fixed}, pairs={pairs}")


def check_odd_char_f5_2() -> None:
    """Verify the F_{5^2} odd-characteristic sharpness counterexample across all 15,625 triples."""
    for root in range(5):
        assert (root * root - 4 * root - 3) % 5 != 0

    e_rows = [[1, 2, 3, 4], [1, 3, 4, 2], [1, 4, 2, 3]]
    for row in e_rows:
        assert sum(row) % 5 == 0
        assert sum(v * v for v in row) % 5 == 0

    cases = 0
    for ix in range(25):
        a0, a1 = ix % 5, ix // 5
        for iy in range(25):
            b0, b1 = iy % 5, iy // 5
            prod0 = a0 * b0 + 3 * a1 * b1
            prod1 = a0 * b1 + a1 * b0 + 4 * a1 * b1
            for iz in range(25):
                c0, c1 = iz % 5, iz // 5
                trival = sum(
                    (a0 + a1 * e_rows[0][pos])
                    * (b0 + b1 * e_rows[1][pos])
                    * (c0 + c1 * e_rows[2][pos])
                    for pos in range(4)
                )
                assert (trival - 4 * (prod0 * c0 + 3 * prod1 * c1)) % 5 == 0
                cases += 1
    assert cases == 15625
    print(f"odd_char_f5_2: irreducible=True, self_ranks=(1,1,1), triples={cases}, 3n+1=7")


def check_genus2_weil_dp() -> None:
    """Enumerate all 23 admissible genus-2 binary Weil polynomials and DP evaluation costs."""
    cost = [0, 1, 3, 6, 9, 13, 15, 22, 24]
    best = [100, 100, 100, 100]
    accepted = 0
    max_b12 = 0

    for tr in range(-5, 6):
        for co in range(-8, 9):
            if tr * tr >= 4 * co and (8 + co) ** 2 >= 8 * tr * tr:
                sums = [0] * 9
                counts = [0] * 9
                sums[0] = 4
                sums[1] = tr
                sums[2] = tr * tr - 2 * co - 8
                sums[3] = tr**3 - 3 * tr * co - 6 * tr
                ok = True
                for j in range(1, 9):
                    if j >= 4:
                        sums[j] = (
                            tr * sums[j - 1]
                            - (4 + co) * sums[j - 2]
                            + 2 * tr * sums[j - 3]
                            - 4 * sums[j - 4]
                        )
                    num = (1 << j) + 1 - sums[j]
                    for d in range(1, j):
                        if j % d == 0:
                            num -= d * counts[d]
                    if num < 0 or num % j != 0:
                        ok = False
                        break
                    counts[j] = num // j
                if ok:
                    accepted += 1
                    score = counts[1] + counts[2]
                    assert score <= 7
                    if score > max_b12:
                        max_b12 = score
                    dp = [1000] * 26
                    dp[0] = 0
                    for deg in range(1, 9):
                        for _ in range(counts[deg]):
                            for i in range(25, 0, -1):
                                for u in range(1, 4):
                                    price = cost[deg] * (2 * u - 1)
                                    if deg >= 3:
                                        assert price >= 2 * u * deg
                                    else:
                                        assert price >= 2 * u * deg - 1
                                    prev_i = i - u * deg
                                    if prev_i < 0:
                                        prev_i = 0
                                    cand = dp[prev_i] + price
                                    if cand < dp[i]:
                                        dp[i] = cand
                    for n in range(9, 13):
                        if dp[2 * n + 1] < best[n - 9]:
                            best[n - 9] = dp[2 * n + 1]

    assert accepted == 23
    assert max_b12 == 7
    assert best == [31, 35, 39, 44]

    # Verify extreme m=0 contradiction for all g = 2..100
    for g in range(2, 101):
        for b in range(g + 1):
            n1 = 3 + b
            n2 = 5 + 4 * g - b
            n3 = 9 - 5 * b
            n4 = 17 - 8 * g + 7 * b
            assert n3 < n1 or n4 < n2

    print(f"genus2_weil_dp: weil_polynomials={accepted}, max_B1_B2={max_b12}, min_costs_n9_12={best}")


def check_s5612_orbit_crosscheck() -> None:
    """Cross-check the 5-cycle canonical reduction of S(5,6,12) codes (4,320 configurations)."""
    reprs: List[int] = []
    cycles = 0
    for mask in range(1024):
        adj = [[0] * 6 for _ in range(6)]
        pos = 0
        for i in range(1, 6):
            for j in range(1, i):
                bit = (mask >> pos) & 1
                adj[i][j] = bit
                adj[j][i] = bit
                pos += 1
        if all(sum(adj[h][1:6]) == 2 for h in range(1, 6)):
            cycles += 1
            if mask < 512:
                reprs.append(mask)
    assert cycles == 12
    assert reprs == [236, 242, 348, 369, 410, 425]

    base_set: set[int] = set()
    kept_sets: List[set[int]] = []
    kept_keys: List[int] = []
    total_cases = 0

    perms = list(itertools.permutations(range(6)))
    assert len(perms) == 720

    for rep_idx, mask in enumerate(reprs):
        adj = [[0] * 6 for _ in range(6)]
        pos = 0
        for i in range(1, 6):
            for j in range(1, i):
                bit = (mask >> pos) & 1
                adj[i][j] = bit
                adj[j][i] = bit
                pos += 1
        mat = [[0] * 6 for _ in range(6)]
        for r in range(6):
            for c in range(6):
                if r == c:
                    mat[r][c] = 0
                elif r == 0 or c == 0:
                    mat[r][c] = 1
                else:
                    mat[r][c] = 2 - adj[r][c]
        wlist: List[int] = []
        mult: dict[int, int] = {}
        for u in range(1, 729):
            digits = [(u // (3**k)) % 3 for k in range(6)]
            word = 0
            for c in range(6):
                if digits[c] != 0:
                    word |= 1 << c
                s = sum(mat[r][c] * digits[r] for r in range(6)) % 3
                if s != 0:
                    word |= 1 << (6 + c)
            wt = word.bit_count()
            assert wt >= 6
            if wt == 6:
                if word not in mult:
                    wlist.append(word)
                mult[word] = mult.get(word, 0) + 1
        assert len(wlist) == 132
        for w in wlist:
            assert mult[4095 - w] == 2
        if rep_idx == 0:
            base_set = set(wlist)

        # Permute right 6 coordinates
        for perm_idx, perm in enumerate(perms):
            # Map each 6-bit right half using perm
            rmap = [0] * 64
            for b_idx in range(6):
                bit_out = 1 << perm[b_idx]
                for lo in range(1 << b_idx):
                    rmap[lo + (1 << b_idx)] = rmap[lo] | bit_out
            shifted = [(w & 63) | (rmap[w >> 6] << 6) for w in wlist]
            total_cases += 1
            if all(s not in base_set for s in shifted):
                kept_sets.append(set(shifted))
                kept_keys.append(720 * rep_idx + perm_idx)

    assert total_cases == 4320
    assert len(kept_sets) == 120
    min_ov = 132
    pairs = 0
    for s in range(len(kept_sets)):
        for t in range(s):
            ov = len(kept_sets[s] & kept_sets[t])
            if ov < min_ov:
                min_ov = ov
            pairs += 1
    assert pairs == 7140 and min_ov == 12
    print(f"s5612_orbit_crosscheck: reprs={len(reprs)}, cases={total_cases}, kept={len(kept_sets)}, pairs={pairs}, min_overlap={min_ov}")


def main(argv: Sequence[str]) -> int:
    flip = "--force-fail" in argv
    if any(arg not in ("--force-fail",) for arg in argv):
        print(f"Usage: {sys.argv[0]} [--force-fail]", file=sys.stderr)
        return 2
    try:
        check_width_f16(flip)
        check_skew_f3_6()
        check_odd_char_f5_2()
        check_genus2_weil_dp()
        check_s5612_orbit_crosscheck()
    except AssertionError:
        print("ASSERTION FAILED", file=sys.stderr)
        return 1
    print("OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
