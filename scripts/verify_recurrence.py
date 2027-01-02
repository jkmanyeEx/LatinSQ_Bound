"""Exact checks for the two proofs of the order-four maximum (Python >= 3.10).

Independent of Lean's matching recursion: count colourings by pairs of 2-factors,
generate masks column by column, and compare only integers and fractions. The
McKay-Wanless entries for 8..11 are inputs, never outputs of our enumeration.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O so that assertions are enabled.")

BASE = (576, 1344, 5376, 13824)
MW = (224, 576, 13824, 32256, 129024, 331776)
WITNESSES = ((15,)*4, (30, 29, 27, 23, 15), (60, 60, 51, 51, 15, 15),
             (120, 120, 120, 15, 23, 39, 71))
B = Q(821, 1000)
INV = Q(452, 1000)


def target(n):
    q, r = divmod(n, 4)
    assert q >= 1
    return 576 ** (q - 1) * BASE[r]


def bits(row):
    while row:
        yield row & -row
        row &= row - 1


def transpose(rows):
    return tuple(sum(1 << i for i, r in enumerate(rows) if (r >> j) & 1)
                 for j in range(len(rows)))


def check_regular(rows, degree):
    assert all(0 <= r < 1 << len(rows) and r.bit_count() == degree
               for r in (*rows, *transpose(rows)))


def double(rows):
    n = len(rows)
    left = tuple(r | (1 << (n+i) if r.bit_count() == 3 else 0)
                 for i, r in enumerate(rows))
    right = tuple((r << n) | (1 << i if r.bit_count() == 3 else 0)
                  for i, r in enumerate(transpose(rows)))
    result = left + right
    check_regular(result, 4)
    return result


def cycles(rows):
    """Count connected components of a spanning 2-factor by merging columns."""
    sets = []
    for r in rows:
        assert r.bit_count() == 2
        for i in range(len(sets)-1, -1, -1):
            if r & sets[i]:
                r |= sets.pop(i)
        sets.append(r)
    return len(sets)


def four(rows):
    """A pair of labelled colours chooses a 2-factor and alternates on its cycles."""
    check_regular(rows, 4)
    n = len(rows)
    pairs = [tuple(a | b for a, b in combinations(bits(row), 2)) for row in rows]
    choice = [0] * n
    # Once a column disappears from the remaining rows its degree must be two.
    closed = [(1 << n)-1] * (n+1)
    for i in reversed(range(n)):
        closed[i] = closed[i+1] & ~rows[i]

    def visit(i, once, twice):
        if closed[i] & ~twice:
            return 0
        if i == n:
            assert twice == (1 << n)-1 and once == 0
            other = [r ^ s for r, s in zip(rows, choice)]
            return 1 << (cycles(choice) + cycles(other))
        total = 0
        for p in pairs[i]:
            if p & twice:
                continue
            choice[i] = p
            total += visit(i+1, once ^ p, twice | (once & p))
        return total
    return visit(0, 0, 0)


def permanent(rows):
    """Ryser inclusion-exclusion, no matching enumeration."""
    n = len(rows)
    return sum((-1)**(n - s.bit_count()) * prod((r & s).bit_count() for r in rows)
               for s in range(1 << n))


def cycles_of_size(n):
    """Normalize one alternating matching to the identity and the other to cycles."""
    for parts in partitions(n, 2):
        rows = []
        for length in parts:
            start = len(rows)
            rows.extend((1 << (start+i)) | (1 << (start+(i+1) % length))
                        for i in range(length))
        yield tuple(rows)


def complements(n):
    """For n=6 the complement is a 2-factor, for n=7 add a disjoint matching."""
    for cycle in cycles_of_size(n):
        rows = tuple(((1 << n)-1) ^ r for r in cycle)
        if n == 6:
            yield rows
        else:
            assert n == 7
            for p in permutations(1 << i for i in range(n)):
                if all(r & x for r, x in zip(rows, p)):
                    yield tuple(r ^ x for r, x in zip(rows, p))


def orbit(rows):
    """Quotient only by relabelling each shore, never by interchanging the two."""
    for p in permutations(1 << i for i in range(len(rows))):
        yield tuple(sorted(sum(p[i] for i in range(len(rows)) if (r >> i) & 1)
                           for r in rows))


def enumerate_small():
    assert tuple(map(four, WITNESSES)) == BASE
    for n in (6, 7):
        covered, values = set(), []
        number = 0
        for rows in complements(n):
            number += 1
            key = tuple(sorted(rows))
            if key not in covered:
                covered.update(orbit(rows))
                values.append(four(rows))
        assert max(values) == target(n) and values.count(target(n)) == 1
        assert tuple(sorted(WITNESSES[n-4])) in covered
        print(f"n={n}: {number} generated, {len(values)} shore-preserving orbits,"
              f" unique maximum {max(values)}")
    assert tuple(target(n) for n in range(6, 12)) == tuple(24*x for x in MW)
    for n, rows in enumerate(WITNESSES, 8):
        assert four(WITNESSES[0] + tuple(r << 4 for r in rows)) == target(n)
    print("MW Table 4 conversion checked (8..11 external).")


def piece(m, k):
    return tuple(((1 << m)-1) ^ ((1 << i) if m == 4 and i < k else 0)
                 for i in range(m))


def five():
    """Enumerate all subsets of the ten missing edges. Do not assume extendibility."""
    count, best, seen = 0, 0, set()
    for missing in cycles_of_size(5):
        edges = [(i, b) for i, r in enumerate(missing) for b in bits(r)]
        assert len(edges) == 10
        for mask in range(1 << len(edges)):
            if mask.bit_count() >= 5:
                continue
            chosen = [edges[j] for j in range(10) if (mask >> j) & 1]
            if len({i for i, _ in chosen}) != len(chosen) or len({b for _, b in chosen}) != len(chosen):
                continue
            rows = [31 ^ r for r in missing]
            for i, b in chosen:
                rows[i] |= b
            seen.add(tuple(rows))
            count += 1
            val = permanent(double(rows))
            # A second calculation. Square the number of internal matchings for
            # each fixed subset of bridges. The two copies must use the same subset.
            interior = local_data(rows)
            assert val == sum(x*x for x in interior.values())
            best = max(best, val)
    assert (count, len(seen), best) == (243, 234, 1352)
    assert best**2 * 10**4 < 7**4 * 24**5
    print(f"width 5: {count} restorations, {len(seen)} distinct labelled matrices,"
          f" max doubled permanent {best}")


def local_data(rows):
    """Rook placements covering all full-degree vertices. Keys are unused endpoints."""
    n = len(rows)
    required = sum(1 << j for j, r in enumerate(transpose(rows)) if r.bit_count() == 4)
    choices = [list(bits(r)) + ([0] if r.bit_count() == 3 else []) for r in rows]
    data = Counter()
    for picked in product(*choices):
        used = sum(picked)
        if used.bit_count() != sum(bool(x) for x in picked) or used & required != required:
            continue
        left = sum(1 << i for i, x in enumerate(picked) if not x)
        right = ((1 << n)-1) ^ used
        assert left.bit_count() == right.bit_count()
        data[left, right] += 1
    return data


def small_cuts(rows):
    """Enumerate all unordered proper splits whose internal crossing edges form a matching."""
    n = len(rows)
    sizes = Counter()
    for m in range(1, (1 << (2*n))-1, 2):
        left, right = m >> n, m & ((1 << n)-1)
        cross = [r & (~right if left >> i & 1 else right) for i, r in enumerate(rows)]
        if all(x.bit_count() <= 1 for x in cross + list(transpose(cross))):
            sizes[left.bit_count(), right.bit_count()] += 1
    return sizes


def pieces():
    cases = [(3, 3, 4608, [6, 18, 9, 1], 760, 9),
             (4, 1, 82944, [18, 6], 700, 77),
             (4, 2, 49152, [14, 20, 2], 690, 12),
             (4, 3, 36096, [11, 33, 15, 1], 690, 12),
             (4, 4, 44160, [9, 44, 42, 12, 1], 690, 2)]
    for m, k, expected, counts, p, e in cases:
        rows = piece(m, k)
        val = four(double(rows))
        assert val == expected and val*m <= 24**m
        assert permanent(double(rows)) == {(3, 3): 82, (4, 1): 360, (4, 2): 304,
                                           (4, 3): 272, (4, 4): 272}[m, k]
        splits = small_cuts(rows)
        assert splits == (Counter({(2, 2): 3}) if m == k == 4 else Counter())
        actual = [0]*(k+1)
        for (x, _), count in local_data(rows).items():
            actual[x.bit_count()] += count
        assert actual == counts
        terms = [c*INV**(m+t)*B**(k-t+t*max(0, 3-t)) for t, c in enumerate(actual)]
        assert 1000*sum(terms) <= p and 1000*terms[-1] <= e
        print(f"piece {(m,k)}: F4(double)={val}, counts={actual}, "
              f"bounds {float(sum(terms)):.9f}, {float(terms[-1]):.9f} (rounded for display)")


def connected(rows):
    reached = 1
    for _ in rows:
        for r in rows:
            if r & reached:
                reached |= r
    return reached == (1 << len(rows))-1


def fixed_colours(rows, fixed):
    """Count actual colour assignments with fixed edges, by row and column states."""
    check_regular(rows, 4)
    assert all(0 <= i < len(rows) and r & (1 << j) and c in (1, 2, 4, 8)
               for (i, j), c in fixed.items() for r in [rows[i]])
    choices = []
    for i, r in enumerate(rows):
        cols = [b.bit_length()-1 for b in bits(r)]
        assignments = [tuple(zip(cols, order)) for order in permutations((1, 2, 4, 8))]
        choices.append([a for a in assignments if all(fixed.get((i, j), c) == c for j, c in a)])

    @cache
    def count(i, used):
        if i == len(rows):
            assert all(x == 15 for x in used)
            return 1
        total = 0
        for assignment in choices[i]:
            if any(used[j] & c for j, c in assignment):
                continue
            after = list(used)
            for j, c in assignment:
                after[j] |= c
            total += count(i+1, tuple(after))
        return total
    return count(0, (0,)*len(rows))


def cut_examples():
    """Concrete stress tests of simultaneous cuts, not extra proof assumptions."""
    # Three K3,3 pieces joined by the first matching around a triangle.
    rows = tuple((7 << (3*i)) | (1 << ((3*i+3+j) % 9))
                 for i in range(3) for j in range(3))
    assert connected(rows)
    count = four(rows)
    assert count**2 <= 4608**3 and 27*count**2 <= 24**9
    print("three K3,3 pieces:", count)
    # Three H5's. Move the edge 0 -> 1 in each block cyclically to the
    # next block. The shifted perfect matching leaves three cubic components.
    block = WITNESSES[1]
    interior = (block[0] ^ 2,) + block[1:]
    rows = tuple((r << (5*i)) | ((2 << (5*((i+1) % 3))) if j == 0 else 0)
                 for i in range(3) for j, r in enumerate(interior))
    match = tuple(1 << (5*((i + (j == 0)) % 3) + (j+1) % 5)
                  for i in range(3) for j in range(5))
    check_regular(match, 1)
    assert connected(rows) and all(a & b for a, b in zip(rows, match))
    cubic = tuple(r ^ (1 << ((j+1) % 5)) for j, r in enumerate(block))
    check_regular(cubic, 3)
    assert connected(cubic)
    assert tuple(a ^ b for a, b in zip(rows, match)) == tuple(
        r << (5*i) for i in range(3) for r in cubic)
    p = permanent(rows)
    assert p**2 <= permanent(double(interior))**3 <= 1352**3
    assert p**4 * 1000**4 < 343**4 * 24**15
    # Test the fourfold weight independently. The two edges at the boundary
    # of the first block are 0 -> 6 and 10 -> 1, in zero-based indices.
    count = four(rows)
    per_colour = fixed_colours(rows, {(0, 6): 1, (10, 1): 1})
    assert fixed_colours(rows, {(0, 6): 1, (10, 1): 2}) == 0
    assert count == 4*per_colour and per_colour == (BASE[1]//4)**3
    print(f"5+5+5: pm={p}, F4={count}, common boundary colour count={per_colour}")


def stars():
    # Insert each column at its three other rows. Both old and new rows may
    # occur, but the latter are indistinguishable until assigned a column.
    result = {()}
    for j in range(4):
        nxt = set()
        for rows in result:
            for k in range(min(3, len(rows)) + 1):
                for old in combinations(range(len(rows)), k):
                    updated = list(rows) + [1 << j]*(3-k)
                    for i in old:
                        updated[i] |= 1 << j
                    nxt.add(tuple(sorted(updated, reverse=True)))
        result = nxt
    return result


def star_value(rows):
    # Injection of the four columns into rows, all remaining rows incur a loss.
    rows = (15,) + rows
    options = [[i for i, r in enumerate(rows) if r & (1 << j)] for j in range(4)]
    assert all(len(c) == 4 for c in options)
    drop = [0, 821, 639, 452, 0]
    value = 0
    for used in product(*options):
        if len(set(used)) == 4:
            value += prod(drop[r.bit_count()] for i, r in enumerate(rows) if i not in used)
    return Q(value, 24*1000**(len(rows)-4))


def star_bounds():
    assert B**12 * 24**3 >= 6**4
    assert Q(639, 1000)**4 * 24 >= 4 and INV**4 * 24 >= 1
    assert Q(639, 1000) <= B**2 and INV <= B**3
    patterns = stars()
    assert len(patterns) == 862
    values = {s: star_value(s) for s in patterns}
    exceptions = {s for s, v in values.items() if v > Q(81, 100)}
    twins = {tuple(sorted([i]*3 + [15-i]*3, reverse=True)) for i in (1, 2, 4, 8)}
    assert exceptions == twins | {(14, 13, 11, 7), (15, 15, 15)}
    assert all(15 not in s for s in exceptions if s != (15, 15, 15))
    for s in twins:
        cols = [tuple(i for i, r in enumerate(s) if r & (1 << j)) for j in range(4)]
        assert sorted(Counter(cols).values()) == [1, 3]
    best = max(values[s] for s in patterns-exceptions)
    assert best == Q(3236969, 4000000)
    print("stars:", len(patterns), "exceptions:", sorted(exceptions),
          "largest ordinary value:", best)


def partitions(n, minimum):
    """Build partitions by the multiplicities of allowed parts, largest first."""
    def visit(total, high):
        if total == 0:
            yield ()
        elif total >= minimum and high >= minimum:
            for k in range(total//high + 1):
                for p in visit(total - k*high, min(high-1, total-k*high)):
                    yield p + (high,)*k
    yield from visit(n, n)


def ivanov(m):
    return (1 << m) + 6 + 2*(-1)**m


def bounds():
    # I(m+2) <= 4 I(m). Check the four base inequalities without roots.
    assert Q(205, 100)**4 <= 24*Q(93, 100)**4
    for m in (3, 4, 5, 6):
        assert ivanov(m) <= Q(205, 100)**m * (Q(7, 5) if m < 5 else 1)
        assert ivanov(m+2) <= 4*ivanov(m)
    assert Q(7, 5)**2 < 3 and Q(7, 5)*Q(93, 100)**6 < 1
    assert Q(7, 5)**2 * Q(93, 100)**32 < Q(204, 1000)
    assert Q(1, 27) < Q(204, 1000)**2 < Q(1, 24)
    for i, j in product(range(4), repeat=2):
        a, c = 4+i, 4+j
        assert target(a)*target(c) <= target(a+c)
        assert (target(a)*target(c) == target(a+c)) == (i*j == 0)
    for n in range(4, 8):
        assert (1000*target(n))**2 > (204 if n == 7 else 388)**2 * 24**n
        assert (target(n)**2 == 24**n) == (n == 4)
        assert target(n)**2 <= 24**n
    print("all 16 residue pairs checked, equality exactly for at least one zero residue")
    total, maxima, sharper = 0, {}, {}
    by_interval, peaks = Counter(), {}
    for n in range(13, 32):
        if n % 4 == 0:
            continue
        u, v = (248, 508) if n == 15 else (312, 679) if n < 19 else (191, 416)
        rows = list(partitions(n, 3))
        # Independent coin-change count guards the completeness of this enumeration.
        ways = [1] + [0]*n
        for h in range(3, n+1):
            for s in range(h, n+1):
                ways[s] += ways[s-h]
        assert len(set(rows)) == len(rows) == ways[n]
        total += len(rows)
        by_interval[u, v] += len(rows)
        for parts in rows:
            assert sum(parts) == n and min(parts) >= 3
            small = sum(m < 5 for m in parts)
            score = (1000*prod(map(ivanov, parts)))**4
            if small <= 2:
                assert score <= v**4 * 24**n
                peaks[v] = max(peaks.get(v, 0), Q(score, 24**n))
            if not small and parts != (5, 5, 5):
                assert score <= u**4 * 24**n
                peaks[u] = max(peaks.get(u, 0), Q(score, 24**n))
        rare3 = 9*(n//3)
        rare = rare3 + 12*(n//4) + 2*n
        assert rare <= 240 and (n != 15 or (rare3 == 45 and rare == 111))
        assert 4*77 <= 343 and 700**3 == 343*1000**2
        limits = [(343, 343), (810, 0), (760, 45 if n == 15 else 240),
                  (690, 120 if n == 15 else 240)]
        cap = 204 if n % 4 == 3 else 388
        for p, e in limits:
            lhs = u*p + (v-u)*e
            assert u <= v and lhs < 1000*cap
            assert lhs**2*24**n < (10**6*target(n))**2
            maxima[u, v] = max(maxima.get((u, v), 0), lhs)
        # Unsplittable candidates from the two widths are jointly disjoint.
        # Check a second set of inequalities without changing the original table.
        assert all(9*a + 12*b + 2*n <= 5*n for a in range(n//3+1)
                   for b in range(n//4+1) if 3*a + 4*b <= n)
        for p, e in [(343, 343), (810, 0), (760, rare3), (690, 5*n)]:
            value = u*p + (v-u)*e
            assert value < 1000*cap
            sharper[u, v] = max(sharper.get((u, v), 0), value)
    assert by_interval == {(312, 679): 81, (248, 508): 17, (191, 416): 1734}
    for key, p in ((312, (6, 7)), (679, (4, 4, 5)), (248, (6, 9)),
                   (508, (4, 4, 7)), (191, (5, 5, 5, 6)), (416, (4, 4, 5, 6))):
        assert peaks[key] == Q((1000*prod(map(ivanov, p)))**4, 24**sum(p))
    assert maxima == {(312, 679): 325200, (248, 508): 202320, (191, 416): 199160}
    assert sharper == {(312, 679): 256938, (248, 508): 200880, (191, 416): 166665}
    print(f"{total} partitions; upper bounds in millionths: {maxima}")
    print("Joint disjointness cross-check, millionths:", sharper)


def interpolation():
    """Certify the two series of improvements using integer powers only."""
    # The manuscript starts at 6 by the two base cases and the step m -> m+2.
    for m in (3, 4):
        assert 24**m * ivanov(m)**4 <= 6**(4*m)
    assert 4**2 * 24 < 36**2
    # Lean starts at the same value using the rough estimate for all widths.
    assert 24**3 * Q(7, 5)**2 < 6**6
    assert Q(449, 100)**4 < 576
    for n in range(12, 20):
        assert (Q(449, 100)**n < target(n)) == (n != 15)

    def cap(m, x, tight):
        fixed = {3: 4608, 4: 82944, 5: target(10)}
        if tight:
            fixed[6] = 62_000_000
        return fixed.get(m, x**(2*m))

    rate = Q(6)
    steps = ((5590, 5301, 5094, 4945, 4836, 4755, 4696, 4652, 4619, 4595, 4580),
             (4548, 4524, 4506, 4492, 4490))
    # For m >= 7, the step from m to m+2 is independent of parity.
    assert 24**2 * 4**4 <= Q(445, 100)**8
    for tight, series in enumerate(steps):
        slope = Q(445 if tight else 452, 100)
        for m in range(3, 7 if tight else 6):
            fixed = cap(m, rate, tight)
            assert 24**m * ivanov(m)**4 * fixed**6 <= Q(449, 100)**(16*m)
        for i in series:
            nxt = Q(i, 1000)
            assert slope * rate**3 <= nxt**4 and nxt >= Q(449, 100)
            for m in range(3, 9):
                cubic = 24**m * ivanov(m)**4
                if m >= (7 if tight else 6):
                    assert cubic <= slope**(4*m)
                assert cubic * cap(m, rate, tight)**6 <= nxt**(16*m)
            rate = nxt
        print(f"End of phase {tight+1}: rate {rate}, {len(series)} steps")
    for n, rate, limit in [(12, Q(458, 100), 62_000_000), (15, Q(449, 100), target(15))]:
        # The two short arguments in the paper separate a single small piece.
        for m in (3, 4, 5):
            assert cap(m, rate, False) <= rate**(2*m)
        for m in (3, 4):
            assert cap(m, rate, False) * rate**(2*(n-m)) < limit**2
        large = {p: prod(map(ivanov, p)) for p in partitions(n, 5) if p != (5, 5, 5)}
        if n == 12:
            assert large == {(12,): 4104, (5, 7): 4752, (6, 6): 5184}
        else:
            assert large == {(15,): 32772, (5, 10): 37152, (6, 9): 37152, (7, 8): 34848}
        assert Q(82, 100)**4 * 24**n * max(large.values())**4 < limit**4
        # Check every partition independently of that grouping.
        tally = Counter()
        for p in partitions(n, 3):
            j = prod(map(ivanov, p))
            if Q(82, 100)**4 * 24**n * j**4 < limit**4:
                tally['first matching'] += 1
            elif prod(cap(m, rate, False) for m in p) < limit**2:
                tally['color cut'] += 1
            else:
                assert p == (5, 5, 5) and 1352**3 * j**2 < limit**2
                tally['matching cut'] += 1
        assert sum(tally.values()) == {12: 9, 15: 17}[n]
        print(f"Width {n} strict comparisons: {dict(tally)}")

    # The extra bounds used in the weighted proof of the same statement.
    assert 82*Q(81, 100)/115 < Q(760, 1000)**2
    assert 304*Q(81, 100)/576 < Q(690, 1000)**2
    for m, k, cost in [(3, 3, 9), (4, 2, 18), (4, 3, 18), (4, 4, 2)]:
        assert (1000 * prod(range(1, m-k+1)))**4 <= cost**4 * 24**(m+k)
    assert (4000*6*Q(5, 6)**2)**4 <= 343**4 * 24**5
    assert 1352**6 * 1000**4 <= 343**4 * 24**15
    assert 7*31 <= 240 and 7*15 <= 120 and 3*15 <= 45


if __name__ == "__main__":
    interpolation()
    enumerate_small()
    pieces()
    five()
    cut_examples()
    star_bounds()
    bounds()
    print("Independent v2 finite checks passed.")
