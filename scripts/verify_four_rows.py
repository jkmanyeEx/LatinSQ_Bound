"""Supplement to 'A sharp bound on four-edge-colorings of four-regular bipartite graphs'.

From the repository root, run: python3 scripts/verify_four_rows.py
All graph inputs are generated here. All numerical comparisons are exact.
"""

from itertools import permutations, product
from math import factorial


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


def main():
    check_cubic_table()
    check_component_table()
    check(factorial(4) * 13_824, 576**2, "McKay-Wanless width-eight conversion")
    four = check_eight_row_witness()
    check(24**3 * 6**4 * 2**6, 6 * four, "four-row improvement factor at order twelve")
    print(f"Eight-row witness: {four} completions")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
