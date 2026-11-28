"""Exact cubic-clock checks and a shortest-schedule census for any positive phase count."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, product


def phase_null(word, phases):
    for phase in range(phases):
        row = word[phase::phases]
        if sum(row) or sum(index * sign for index, sign in enumerate(row)):
            return False
    return all(sum(tick**power * sign for tick, sign in enumerate(word)) == 0 for power in (2, 3))


def spectral_null(word, phases):
    coefficients = list(word)
    for shift in (phases, phases, 1, 1):
        if len(coefficients) <= shift:
            return False
        quotient = [0] * (len(coefficients) - shift)
        for degree in range(len(coefficients) - 1, shift - 1, -1):
            quotient[degree - shift] = coefficients[degree]
            coefficients[degree - shift] += coefficients[degree]
        if any(coefficients[:shift]):
            return False
        coefficients = quotient
    return True


def chronological(rows):
    return tuple(sign for clock_round in zip(*rows) for sign in clock_round)


def distance(left, right):
    return sum(first != second for first, second in zip(left, right))


def predicted(phases, blocks):
    if blocks == 1:
        return phases % 4 == 0
    return blocks >= 2 and (phases % 2 == 0 or blocks % 2 == 0 and (blocks >= 4 or phases >= 3))


def negate(row):
    return tuple(-sign for sign in row)


def seed(signature):
    return tuple(1 if symbol == '+' else -1 for symbol in signature)


def witness(phases, blocks):
    eight = seed('+--+-++-')
    twelve = seed('+-+---+++-+-')
    if blocks == 1:
        quarter = phases // 4
        pattern = (1,) * quarter + (-1,) * (2 * quarter) + (1,) * quarter
        return [tuple(bit * sign for sign in seed('+--+')) for bit in pattern]
    if phases % 2 == 0:
        row = eight * (blocks // 2) if blocks % 2 == 0 else twelve + eight * ((blocks - 3) // 2)
        return [row, negate(row)] * (phases // 2)
    if blocks == 2:
        side = seed('+--++--+')
        return [side, seed('-+-++-+-'), side] + [eight, negate(eight)] * ((phases - 3) // 2)
    sixteen = eight + negate(eight)
    twenty_four = twelve + negate(twelve)
    units = blocks // 2
    row = sixteen * (units // 2) if units % 2 == 0 else twenty_four + sixteen * ((units - 3) // 2)
    return [row] * phases


@lru_cache(maxsize=None)
def balanced_rows(rounds):
    rows = []
    for positives in combinations(range(rounds), rounds // 2):
        if 2 * sum(positives) == rounds * (rounds - 1) // 2:
            chosen = set(positives)
            rows.append(tuple(1 if tick in chosen else -1 for tick in range(rounds)))
    return tuple(rows)


def record(table, key, ways, cost, optimal):
    if key not in table:
        table[key] = (ways, cost, optimal)
        return
    seen, best, winners = table[key]
    if cost < best:
        best, winners = cost, optimal
    elif cost == best:
        winners += optimal
    table[key] = (seen + ways, best, winners)


def shortest_census(phases):
    if phases < 1:
        raise ValueError('the phase count must be positive')
    rounds = 4 if phases % 4 == 0 else 16 if phases == 1 else 8
    rows = balanced_rows(rounds)
    if phases == 1:
        costs = [distance(row, row[1:]) for row in rows if phase_null(row, 1)]
        return rounds, len(costs), min(costs), costs.count(min(costs))

    contributions = []
    for phase in range(phases):
        terms = []
        for row in rows:
            values = [sum(sign * (phase + phases * tick)**power for tick, sign in enumerate(row))
                      for power in (2, 3)]
            assert all(value % phases**2 == 0 for value in values)
            terms.append(tuple(value // phases**2 for value in values))
        contributions.append(terms)

    possible = [set() for _ in range(phases + 1)]
    possible[-1].add((0, 0))
    for phase in reversed(range(phases)):
        possible[phase] = {(square + extra, cube + more)
                           for square, cube in possible[phase + 1] for extra, more in contributions[phase]}
    adjacent = [[distance(left, right) for right in rows] for left in rows]
    seams = [[distance(last, first[1:]) for first in rows] for last in rows]
    totals = {}
    for initial, (square, cube) in enumerate(contributions[0]):
        if (-square, -cube) not in possible[1]:
            continue
        states = {(initial, square, cube): (1, 0, 1)}
        for phase in range(1, phases):
            following = {}
            for (previous, accumulated, cubic), (ways, cost, winners) in states.items():
                for current, (extra, more) in enumerate(contributions[phase]):
                    new_square, new_cube = accumulated + extra, cubic + more
                    if (-new_square, -new_cube) in possible[phase + 1]:
                        record(following, (current, new_square, new_cube), ways,
                               cost + adjacent[previous][current], winners)
            states = following
        for (last, square, cube), (ways, cost, winners) in states.items():
            assert (square, cube) == (0, 0)
            record(totals, 0, ways, cost + seams[last][initial], winners)
    return (rounds, *totals[0])


def main():
    for phases in range(1, 5):
        for ticks in range(1, 13):
            found = False
            for word in product((-1, 1), repeat=ticks):
                cancels = phase_null(word, phases)
                assert cancels == spectral_null(word, phases)
                found |= cancels
            blocks, extra = divmod(ticks, 4 * phases)
            assert found == (extra == 0 and predicted(phases, blocks))
    cases = 0
    for phases in range(1, 14):
        for blocks in range(1, 11):
            if predicted(phases, blocks):
                word = chronological(witness(phases, blocks))
                assert len(word) == 4 * phases * blocks
                assert phase_null(word, phases) and spectral_null(word, phases)
                if blocks == 1:
                    assert distance(word, word[1:]) == 10
                cases += 1
    results = [shortest_census(phases) for phases in range(1, 12)]
    for phases in range(1, 5):
        rounds, total, best, winners = results[phases - 1]
        costs = []
        for schedule in product(balanced_rows(rounds), repeat=phases):
            word = chronological(schedule)
            if phase_null(word, phases):
                costs.append(distance(word, word[1:]))
        assert (len(costs), min(costs), costs.count(min(costs))) == (total, best, winners)
    print(f'PASS cubic | 48 finite length checks | {cases} exact witnesses | '
          f'shortest (rounds, designs, switches, minimizers) q=1..11: {results}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--phases', type=int, help='count and optimize shortest schedules for this number of phases')
    options = parser.parse_args()
    if options.phases is None:
        main()
    else:
        print('rounds, designs, switches, minimizers:', shortest_census(options.phases))
