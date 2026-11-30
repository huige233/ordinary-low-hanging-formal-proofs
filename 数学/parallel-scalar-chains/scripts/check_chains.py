from argparse import ArgumentParser
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import inf


THIRD_DEFICITS = {4, 6, 7, 9, 10, 11, 13, 19, 21}
BAND_LIMIT = 33


def outputs(stock, signed):
    result = set()
    for left, right in combinations_with_replacement(sorted(stock), 2):
        result.add(left + right)
        if signed and right > left:
            result.add(right - left)
    return result - stock


def next_states(states, signed, width):
    following = set()
    for stock in states:
        choices = outputs(stock, signed)
        limit = len(choices) if width is None else min(width, len(choices))
        for count in range(limit + 1):
            for batch in combinations(choices, count):
                following.add(stock.union(batch))
    return following


def last_round(states, signed):
    best = {}
    for stock in states:
        for value in outputs(stock, signed):
            best[value] = min(best.get(value, inf), len(stock))
    return best


def check_interval(depth, best, signed):
    ceiling = 2**depth
    interval = range(ceiling // 2 + 1, ceiling + 1)
    maximum = {value for value in interval if best[value] == 2*depth - 2}
    if depth == 2:
        assert maximum == {3, 4}, maximum
    if depth >= 3:
        assert maximum == {ceiling - 1}, maximum
    if signed and depth >= 4:
        second = {value for value in interval if best[value] == 2*depth - 3}
        assert second == {ceiling - 2, ceiling - 3, ceiling - 5}, second
    assert max(best[value] for value in interval) <= 2*depth - 2


def near_ceiling_solver(fourth_round, signed, width):
    def mask(values):
        return sum(1 << value for value in values)

    fifth_round = [(mask(stock), mask(stock | outputs(stock, signed)), len(stock) - 1)
                   for stock in fourth_round]

    @cache
    def solve(depth, deficits):
        if depth == 5:
            assert all(0 <= deficit < 32 for deficit in deficits)
            required = mask(32 - deficit for deficit in deficits)
            limit = len(deficits) if width is None else width
            costs = (cost + fresh for stock, available, cost in fifth_round
                     if required & ~available == 0
                     if (fresh := (required & ~stock).bit_count()) <= limit)
            return min(costs, default=inf)
        previous = 2**(depth - 1)
        assert depth > 5 and all(0 <= deficit < 2*previous for deficit in deficits)
        if max(deficits) >= previous:
            options = []
            for deficit in deficits:
                value = 2*previous - deficit
                choices = [(1, (previous-left, previous-(value-left)))
                           for left in range(max(1, value-previous), value//2 + 1)]
                if value <= previous:
                    choices.append((0, (previous-value,)))
                    if signed:
                        choices.extend((1, (previous-left, previous-(left+value)))
                                       for left in range(1, previous-value+1))
                options.append(choices)
            best = inf
            for split in product(*options):
                work = sum(paid for paid, _ in split)
                if width is None or work <= width:
                    parents = frozenset(value for _, operands in split for value in operands)
                    best = min(best, work + solve(depth-1, parents))
            return best
        if width is not None and len(deficits) > width:
            return inf
        options = [[(part, deficit - part) for part in range(deficit // 2 + 1)]
                   for deficit in deficits]
        parents = {frozenset(value for pair in split for value in pair)
                   for split in product(*options)}
        return len(deficits) + min(solve(depth - 1, previous) for previous in parents)

    return solve


def pair_cost(signed, left, right):
    total = left + right
    if signed:
        if total <= 21 and (left or right not in {8, 12, 14, 15, 16, 17, 18, 20}):
            return 9
        if total <= 17 and (left, right) != (0, 16):
            return 8
    elif total <= 17 and (left or right in {1, 2, 3, 5, 9, 17}):
        if (left, right) not in {(4, 8), (4, 12)}:
            return 10
    return 0


def check_joint_bounds(signed, solve):
    for left, right in combinations(range(22), 2):
        cost = pair_cost(signed, left, right)
        if cost == 0:
            continue
        assert solve(6, frozenset((left, right))) >= cost, (left, right, cost)
        for first, second in product(range(left // 2 + 1), range(right // 2 + 1)):
            parents = sorted({first, left - first, second, right - second})
            assert any(pair_cost(signed, a, b) >= cost for a, b in combinations(parents, 2)), (
                left, right, parents, cost)


def work_at_seven(signed, deficit):
    if deficit == 33:
        return 8 if signed else 10
    binary = 12 - (deficit - 1).bit_count()
    saving = {9: 1, 17: 2, 18: 1, 25: 1}.get(deficit, 0)
    return binary - saving if signed else binary


@cache
def supporting_pairs(pair):
    splits = [[(part, deficit - part) for part in range(deficit // 2 + 1)]
              for deficit in sorted(set(pair))]
    groups = []
    for split in product(*splits):
        parents = sorted({operand for operands in split for operand in operands})
        groups.append([(left, right) for left, right in combinations_with_replacement(parents, 2)
                       if right > 0 and (left == right or left + right <= BAND_LIMIT)])
    return groups


def check_stability_certificate(signed, solve, print_certificate):
    pairs = [(left, right) for right in range(1, BAND_LIMIT + 1) for left in range(right + 1)
             if left == right or left + right <= BAND_LIMIT]
    table = {}
    for pair in pairs:
        targets = frozenset(pair)
        exact = solve(6, targets)
        if pair in {(0, 1), (1, 1)}:
            table[pair] = exact
        else:
            forced = sum(64 - deficit > 32 for deficit in targets)
            table[pair] = min(exact, 8 + forced)

    def next_bound(pair):
        previous = min(max(table[parent] for parent in group) for group in supporting_pairs(pair))
        return len(set(pair)) + previous

    while True:
        revised = {pair: min(table[pair], next_bound(pair) - 2) for pair in pairs}
        if revised == table:
            break
        table = revised
    assert min(table.values()) > 0
    for deficit in range(1, BAND_LIMIT + 1):
        assert next_bound((deficit, deficit)) == work_at_seven(signed, deficit), (signed, deficit)
    if print_certificate:
        print(f"Depth-six certificate ({'add/subtract' if signed else 'add only'})")
        for left in range((BAND_LIMIT + 1) // 2):
            row = sum(table.get((left, right), 0) << (4 * right) for right in range(BAND_LIMIT + 1))
            print(f"row {left:2d}  {row:#x}")
        diagonal = sum(table[deficit, deficit] << (4 * deficit) for deficit in range(1, BAND_LIMIT + 1))
        print(f"diagonal {diagonal:#x}")


def check(print_certificate=False):
    for signed, width in product((False, True), (2, None)):
        states = {frozenset({1})}
        for depth in range(1, 6):
            best = last_round(states, signed)
            if depth >= 2:
                check_interval(depth, best, signed)
            if depth < 5:
                states = next_states(states, signed, width)
        solve = near_ceiling_solver(states, signed, width)
        if width is None:
            check_joint_bounds(signed, solve)
            check_stability_certificate(signed, solve, print_certificate)
        for depth in range(5, 12):
            if depth == 5:
                expected = {1: 8, 2: 7, 3: 7, 5: 7, 9: 6 if signed else 7}
            elif depth == 6:
                expected = {d: work_at_seven(signed, d) - 2 for d in range(1, 32)}
                if not signed:
                    expected.update({17: 8, 25: 7})
            else:
                expected = {d: work_at_seven(signed, d) + 2*(depth - 7) for d in range(1, BAND_LIMIT + 1)}
            for deficit, work in expected.items():
                actual = solve(depth, frozenset({deficit}))
                assert actual == work, (signed, width, depth, deficit, actual, work)
            if signed and depth >= 6:
                third = {deficit for deficit in range(32) if solve(depth, frozenset({deficit})) == 2*depth - 4}
                assert third == THIRD_DEFICITS, (depth, third)
        mode = "add/subtract" if signed else "add only"
        print(f"{mode}, width {width or 'unbounded'}: all targets 2..32; "
              "deficits 1..31 at depth 6 and 1..33 at depths 7..11; "
              + ("signed third tier among deficits 0..31 at depths 6..11; " if signed else "")
              + ("both joint lower-bound certificates; " if width is None else "") + "OK")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument('--print-certificate', action='store_true', help='print the packed Lean pair tables')
    check(parser.parse_args().print_certificate)
