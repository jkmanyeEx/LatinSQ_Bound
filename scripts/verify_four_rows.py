"""Supplement to 'A sharp bound on four-edge-colorings of four-regular bipartite graphs'.

From the repository root, run: python3 scripts/verify_four_rows.py
The only external count is R_7_12 from James Staff, OEIS A401310.
All graph inputs are generated here. All numerical comparisons are exact.
"""

from fractions import Fraction
from itertools import permutations, product
from math import factorial


R_7_12 = 538_711_617_897_018_863_809_985_500_686_581_760


def check(actual, expected, description):
    if actual != expected:
        raise ValueError(f"{description}: computed {actual}, expected {expected}")


def partitions(total, minimum):
    """Yield all nondecreasing partitions whose parts are at least minimum."""
    if total == 0:
        yield ()
        return
    for first in range(minimum, total + 1):
        for suffix in partitions(total - first, first):
            yield (first,) + suffix


def perfect_matchings(rows, index=0, used=0):
    """Yield the chosen right-vertex bit for each left vertex in order."""
    if index == len(rows):
        yield ()
        return
    choices = rows[index] & ~used
    while choices:
        bit = choices & -choices
        choices ^= bit
        for suffix in perfect_matchings(rows, index + 1, used | bit):
            yield (bit,) + suffix


def component_count(rows):
    """Count components of a positive-degree bipartite graph with equal parts."""
    unseen = (1 << len(rows)) - 1
    components = 0
    while unseen:
        reached = unseen & -unseen
        while True:
            previous = reached
            for neighbors in rows:
                if neighbors & reached:
                    reached |= neighbors
            if reached == previous:
                break
        unseen &= ~reached
        components += 1
    return components


def connected_cubic_graphs(size):
    """Represent every residual cycle type once, then adjoin a matching."""
    full = (1 << size) - 1
    seen = set()
    for half_lengths in partitions(size, 2):
        cycles = []
        for length in half_lengths:
            start = len(cycles)
            for offset in range(length):
                neighbor = start + offset
                successor = start + (offset + 1) % length
                cycles.append((1 << neighbor) | (1 << successor))
        complement = [full ^ row for row in cycles]
        for matching in perfect_matchings(complement):
            rows = tuple(row | bit for row, bit in zip(cycles, matching))
            if rows not in seen and component_count(rows) == 1:
                seen.add(rows)
                yield rows


def cubic_count_by_matchings(rows):
    """A first matching leaves two alternating colorings per even cycle."""
    total = 0
    for matching in perfect_matchings(rows):
        residual = tuple(row ^ bit for row, bit in zip(rows, matching))
        total += 2 ** component_count(residual)
    return total


def count_by_edge_colors(rows, degree):
    """Assign named colors at the left vertices and test them on the right."""
    size = len(rows)
    orders = []
    for neighbors in rows:
        endpoints = [1 << j for j in range(size) if neighbors & (1 << j)]
        check(len(endpoints), degree, "left degree")
        orders.append(list(permutations(endpoints)))

    def extend(index, occupied):
        if index == size:
            return 1
        count = 0
        for endpoints in orders[index]:
            if any(mask & bit for mask, bit in zip(occupied, endpoints)):
                continue
            updated = tuple(mask | bit for mask, bit in zip(occupied, endpoints))
            count += extend(index + 1, updated)
        return count

    return extend(0, (0,) * degree)


def ivanov_bound(size):
    """Ivanov, Theorem 3.1(4), on 2*size vertices for size >= 3."""
    return 2**size + (8 if size % 2 == 0 else 4)


def check_cubic_table():
    expected = {4: (5, 24), 5: (24, 36), 6: (304, 72), 7: (2240, 132)}
    check(count_by_edge_colors((7, 7, 7), 3), ivanov_bound(3), "F_3(K_3,3)")
    for size, target in expected.items():
        tested, maximum = 0, 0
        for rows in connected_cubic_graphs(size):
            value = cubic_count_by_matchings(rows)
            check(value, count_by_edge_colors(rows, 3), f"cubic graph {rows}")
            tested += 1
            maximum = max(maximum, value)
        check((tested, maximum), target, f"cubic table at part size {size}")
        check(maximum**4 <= 24**size, True, "comparison to b^m")
        check(maximum, ivanov_bound(size), "Ivanov bound attained at this part size")
        print(f"m={size}: {tested} distinct generated matrices, maximum F_3={maximum}")


def check_component_table():
    expected = {
        (12,): 4104, (3, 9): 6192, (4, 8): 6336, (5, 7): 4752,
        (6, 6): 5184, (3, 3, 6): 10368, (3, 4, 5): 10368,
        (4, 4, 4): 13824, (3, 3, 3, 3): 20736,
    }
    computed = {}
    for parts in partitions(12, 3):
        value = 1
        for size in parts:
            value *= ivanov_bound(size)
        computed[parts] = value
    check(computed, expected, "all component-size partitions of twelve")
    threshold = 24**3
    check({p for p, value in computed.items() if value > threshold},
          {(3, 3, 3, 3)}, "the only partition exceeding the threshold")
    print("Order-twelve cubic partition bounds:", computed)
    check((threshold - 2) * threshold + computed[3, 3, 3, 3],
          threshold**2 - 6912, "unique exceptional matching")


def check_eight_row_witness():
    symbols = set(product(range(3), range(4)))
    columns = sorted(symbols)
    rows = [[((a + delta) % 3, (t + shift) % 4) for a, t in columns]
            for delta, shift in product((1, 2), range(4))]
    for row in rows:
        check(set(row), symbols, "symbols in a witness row")
    for (a, _), entries in zip(columns, zip(*rows)):
        check(len(set(entries)), 8, "distinct entries in a witness column")
        check(symbols - set(entries), {(a, t) for t in range(4)}, "available symbols")
    block_count = count_by_edge_colors((15,) * 4, 4)
    check(block_count, 576, "F_4(K_4,4)")
    maximum = block_count**3
    check(maximum, 191_102_976, "ordered completions of the eight-row witness")
    return maximum


def floor_root(number, degree):
    """Largest integer whose degree-th power does not exceed number."""
    low, high = 0, 1 << ((number.bit_length() + degree - 1) // degree)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**degree <= number:
            low = mid
        else:
            high = mid
    return low


def check_two_column_table():
    expected = {
        1: ((3777, 4601, None), 97240),
        2: ((3650, 4446, 5415), 97032),
        3: ((3527, 4296, 5233), 97058),
    }
    totals = []
    universe = set(range(12))
    for overlap, target in expected.items():
        left = set(range(5))
        right = set(range(overlap)) | set(range(5, 10 - overlap))
        common = left & right
        floors = [None] * 3
        weights = [0] * 3
        total = 0
        for first, second in product(left, right):
            if first == second:
                continue
            chosen = {first, second}
            j = len(chosen & common)
            powered_bound = 1
            for symbol in universe - chosen:
                degree = 5 - int(symbol in left) - int(symbol in right)
                powered_bound *= factorial(degree) ** (60 // degree)
            bound = floor_root(powered_bound, 60)
            if floors[j] is not None:
                check(bound, floors[j], "equal bounds within an overlap type")
            floors[j] = bound
            weights[j] += 1
            total += bound
        s = overlap
        check(weights, [(5 - s)**2, 2 * s * (5 - s), s * (s - 1)], "pair weights")
        check((tuple(floors), total), target, f"overlap table at s={s}")
        print(f"s={s}: weights {weights}, matching bound {total}")
        totals.append(total)
    derangements = sum(all(i != v for i, v in enumerate(p))
                       for p in permutations(range(6)))
    check(derangements**2, 70_225, "two six-by-six components")
    return max(totals + [derangements**2])


def main():
    check_cubic_table()
    check_component_table()
    check(factorial(4) * 13_824, 576**2, "McKay-Wanless width-eight conversion")
    four = check_eight_row_witness()
    eighth = check_two_column_table()
    numerator = R_7_12 * eighth * four
    quotient, remainder = divmod(numerator, factorial(5))
    check(remainder, 0, "normalization by 5!")
    check(quotient, 83_423_325_107_037_049_841_271_220_411_324_564_197_888_491_520,
          "upper bound for R_12")
    check(quotient < 8343 * 10**43, True, "rounded scientific upper bound")
    coarse = floor_root(120**12, 5)
    check(coarse, 97_731, "single-row Bregman bound")
    check(Fraction(coarse - eighth, coarse), Fraction(491, 97731), "relative reduction")
    check(24**3 * 6**4 * 2**6, 6 * four, "four-row improvement factor at order twelve")
    baseline, rest = divmod(R_7_12 * coarse * 24**3 * 6**4 * 2**6, factorial(5))
    check(rest, 0, "normalization of the row-by-row bound")
    check(baseline, 503_067_358_249_846_025_382_801_993_542_934_655_509_492_400_128,
          "integer row-by-row Bregman baseline")
    check(Fraction(baseline, quotient), Fraction(6 * coarse, eighth), "baseline ratio")
    print(f"Eight-row witness: {four} completions")
    print(f"Row-by-row order-twelve upper bound: {baseline}")
    print(f"Reduced order-twelve upper bound: {quotient}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
