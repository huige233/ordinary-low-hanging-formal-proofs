from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import inf


THIRD_DEFICITS = {4, 6, 7, 9, 10, 11, 13, 19, 21}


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
        assert depth > 5 and max(deficits) < 2**(depth - 1)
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


def check():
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
        for depth in range(5, 11):
            expected = {1: 2*depth - 2, 2: 2*depth - 3, 3: 2*depth - 3,
                        5: 2*depth - 3, 9: 2*depth - (4 if signed else 3)}
            for deficit, work in expected.items():
                actual = solve(depth, frozenset({deficit}))
                assert actual == work, (depth, deficit, actual, work)
            if depth >= 6:
                pure = 8 if depth == 6 else 2*depth - 3
                actual = solve(depth, frozenset({17}))
                assert actual == (2*depth - 5 if signed else pure), (depth, actual)
                if signed:
                    third = {deficit for deficit in range(32)
                             if solve(depth, frozenset({deficit})) == 2*depth - 4}
                    assert third == THIRD_DEFICITS, (depth, third)
        mode = "add/subtract" if signed else "add only"
        print(f"{mode}, width {width or 'unbounded'}: all targets 2..32; "
              "deficits 1,2,3,5,9 at depths 5..10; deficit 17 at depths 6..10; "
              + ("signed third tier among deficits 0..31 at depths 6..10; " if signed else "")
              + ("joint lower-bound certificate; " if width is None else "") + "OK")


if __name__ == "__main__":
    check()
