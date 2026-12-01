"""Exact minimax costs for a global budget of announced gate-output erasures."""

from functools import cache
from itertools import product
from math import inf

from check_chains import outputs
from width_frontier import sources


def exact(depth, target, signed, losses=1):
    if losses < 0:
        raise ValueError("losses must be nonnegative")
    needed = [{target}]
    for level in range(depth, 0, -1):
        needed.append({operand for value in needed[-1]
                       for _, operands in sources(signed, 2**(level - 1), value)
                       for operand in operands})
    needed.reverse()

    @cache
    def solve(level, stock, remaining):
        if level == depth:
            return 0 if target in stock else inf
        required = needed[level + 1]
        retained = stock & required
        new = tuple(outputs(stock, signed) & required)
        best = inf
        for counts in product(range(remaining + 2), repeat=len(new)):
            following = retained.union(value for value, count in zip(new, counts) if count)
            paid = sum(counts)
            worst = solve(level + 1, following, remaining)
            if paid + worst >= best:
                continue
            vulnerable = [(value, count) for value, count in zip(new, counts) if 0 < count <= remaining]
            for mask in range(1, 1 << len(vulnerable)):
                erased = [entry for index, entry in enumerate(vulnerable) if mask & (1 << index)]
                spent = sum(count for _, count in erased)
                if spent <= remaining:
                    survivors = following.difference(value for value, _ in erased)
                    worst = max(worst, solve(level + 1, survivors, remaining - spent))
                    if paid + worst >= best:
                        break
            best = min(best, paid + worst)
        return best

    return solve(0, frozenset({1}), losses)


if __name__ == "__main__":
    for depth in range(3, 11):
        target = 2**depth - 2
        expected = 6 if depth == 3 else 4 * depth - 7
        results = [exact(depth, target, signed) for signed in (False, True)]
        if results != [expected, expected]:
            raise ValueError((depth, results, expected))
        print(f"k={depth}, n={target}, pure/signed={results}")
    for losses, depth in ((0, 3), (2, 4), (3, 5)):
        target = 2**depth - 1
        expected = (losses + 1) * (2 * depth - 2)
        results = [exact(depth, target, signed, losses) for signed in (False, True)]
        if results != [expected, expected]:
            raise ValueError((losses, depth, results, expected))
        print(f"losses={losses}, k={depth}, n={target}, pure/signed={results}")
