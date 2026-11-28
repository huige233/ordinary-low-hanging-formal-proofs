"""Compare the exact four-colour enumerator at q=2 on each vertex count."""

import argparse
from itertools import product


def enumerate_graphs(limit):
    colours = range(4)
    factors = [[(1 << c) * (15 - (1 << c)) ** n for c in colours]
               for n in range(limit + 1)]
    pair = [[tuple((sum(factors[x]) - factors[x][c]) * factors[y][c] for c in colours)
             for y in range(limit + 1)] for x in range(limit + 1)]
    totals = [[sum(vector) for vector in row] for row in pair]
    checked = 0
    for leaves in range(2, limit + 1):
        seen = {}
        for x in range(1, leaves // 2 + 1):
            for w in range(x, leaves - x + 1):
                inside = leaves - x - w
                for y in range(inside + 1 if x < w else inside // 2 + 1):
                    z = inside - y
                    left, right = pair[x][y], pair[w][z]
                    key = totals[x][y] * totals[w][z] - sum(a * b for a, b in zip(left, right))
                    if key in seen:
                        raise ValueError(f'Equal evaluations on {seen[key]} and {(x, y, z, w)}')
                    seen[key] = x, y, z, w
        checked += len(seen)
    return checked


def direct_check():
    colours = range(4)
    legal = [spine for spine in product(colours, repeat=4) if all(a != b for a, b in zip(spine, spine[1:]))]
    assert len(legal) == 108
    for leaves in ((1, 0, 0, 1), (3, 0, 5, 1), (2, 4, 0, 3)):
        weights = [[2 ** c * (15 - 2 ** c) ** n for c in colours] for n in leaves]
        direct = sum(weights[0][a] * weights[1][b] * weights[2][c] * weights[3][d] for a, b, c, d in legal)
        left = [(sum(weights[0]) - weights[0][b]) * weights[1][b] for b in colours]
        right = [(sum(weights[3]) - weights[3][c]) * weights[2][c] for c in colours]
        assert direct == sum(left[b] * right[c] for b in colours for c in colours if b != c)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vertices', type=int, default=100)
    args = parser.parse_args()
    if args.vertices < 6:
        parser.error('A four-spine caterpillar has at least six vertices.')
    direct_check()
    count = enumerate_graphs(args.vertices - 4)
    print(f'Vertices 6..{args.vertices}: {count} reversal classes, all exact P(2) values distinct within each order.')
