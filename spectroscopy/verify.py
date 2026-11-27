"""Certify minimax concentration error with a faulty spectral channel."""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from itertools import combinations, product
from math import comb

import z3


Q = Fraction
GRID = tuple(range(-6, 7))
SINGULAR = (0, 1, 2, 3)
ALIAS = (Q(1), Q(-1), Q(-9, 10), Q(3, 5))
FULL_WITNESS = (Q(42772, 9891), Q(-3280, 9891), Q(-1207, 1099), Q(8, 3297))
RESULTS = {
    6: (Q(233359, 20064), 1),
    7: (Q(2516, 315), 4),
    8: (Q(740, 171), 1),
    9: (Q(42772, 9891), 3),
    10: (Q(42772, 9891), 10),
    11: (Q(42772, 9891), 10),
    12: (Q(42772, 9891), 5),
    13: (Q(42772, 9891), 1),
}
Vector = tuple[Q, ...]
Channels = tuple[int, ...]


def response(t: int) -> Vector:
    return (Q(1, 1 + t*t), Q(1, 1 + (t-3)**2), Q(1), Q(t))


def dot(left: Vector, right: Vector) -> Q:
    return sum((a*b for a, b in zip(left, right, strict=True)), Q(0))


def inverse(matrix: tuple[Vector, ...]) -> tuple[Vector, ...] | None:
    size = len(matrix)
    augmented = [
        list(row) + [Q(int(index == column)) for column in range(size)]
        for index, row in enumerate(matrix)
    ]
    for column in range(size):
        pivot = next((index for index in range(column, size) if augmented[index][column]), None)
        if pivot is None:
            return None
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        pivot_value = augmented[column][column]
        augmented[column] = [value / pivot_value for value in augmented[column]]
        for index in range(size):
            if index != column and augmented[index][column]:
                multiplier = augmented[index][column]
                augmented[index] = [a - multiplier*b for a, b in zip(augmented[index], augmented[column])]
    return tuple(tuple(row[size:]) for row in augmented)


@dataclass(frozen=True)
class Basis:
    bound: Q
    witnesses: tuple[tuple[frozenset[int], Vector], ...]


def bases(rows: dict[int, Vector]) -> dict[Channels, Basis]:
    result = {}
    for basis in combinations(rows, 4):
        matrix = tuple(rows[channel] for channel in basis)
        invert = inverse(matrix)
        if invert is None:
            continue
        contrast = invert[0]
        assert tuple(dot(contrast, column) for column in zip(*matrix)) == (1, 0, 0, 0)
        bound = sum(map(abs, contrast))
        signs = [(1,) if item > 0 else (-1,) if item < 0 else (-1, 1) for item in contrast]
        witnesses = []
        for orientation in product(*signs):
            vector = tuple(dot(line, orientation) for line in invert)
            assert vector[0] == bound
            good = frozenset(channel for channel, line in rows.items() if abs(dot(line, vector)) <= 1)
            witnesses.append((good, vector))
        result[basis] = Basis(bound, tuple(witnesses))
    return result


def common_widths(rows: dict[int, Vector], catalog: dict[Channels, Basis]):
    widths = {}
    for size in range(4, len(rows)-1):
        for shared in combinations(rows, size):
            choices = [catalog[block] for block in combinations(shared, 4) if block in catalog]
            if not choices:
                assert shared == SINGULAR and ALIAS[0] == 1
                assert all(dot(rows[channel], ALIAS) == 0 for channel in shared)
                widths[shared] = None
                continue
            best = min(item.bound for item in choices)
            witness = next(
                (vector for item in choices if item.bound == best
                 for good, vector in item.witnesses if good.issuperset(shared)), None,
            )
            assert witness is not None and witness[0] == best, shared
            widths[shared] = best
    return widths


def zq(value: Q):
    return z3.RealVal(f"{value.numerator}/{value.denominator}")


def zsignal(row: Vector, vector):
    return sum(zq(coefficient)*variable for coefficient, variable in zip(row, vector, strict=True))


def check_selected_upper(design: Channels, rows: dict[int, Vector], radius: Q) -> None:
    vector = z3.Reals('signal_c signal_q intercept slope')
    inside = []
    for channel in design:
        residual = zsignal(rows[channel], vector)
        inside.append(z3.And(-1 <= residual, residual <= 1))
    solver = z3.Solver()
    solver.add(z3.AtLeast(*inside, len(design) - 2), vector[0] > zq(radius))
    assert solver.check() == z3.unsat, (design, radius)


def concentration_interval(observations: dict[int, Q], epsilon: Q, rows: dict[int, Vector]):
    """Extreme feasible concentrations over all choices of the one faulty channel."""

    if epsilon < 0 or not observations or not observations.keys() <= rows.keys():
        raise ValueError('Supply a nonnegative error budget and calibrated channels.')
    vector = z3.Reals('sample_c sample_q sample_intercept sample_slope')
    lower, upper = [], []
    for omitted in observations:
        constraints = [vector[0] >= 0, vector[1] >= 0]
        for channel, reading in observations.items():
            if channel != omitted:
                delta = zq(reading) - zsignal(rows[channel], vector)
                constraints.extend((-zq(epsilon) <= delta, delta <= zq(epsilon)))
        for minimizing, endpoints in ((True, lower), (False, upper)):
            solver = z3.Optimize()
            solver.add(*constraints)
            goal = solver.minimize(vector[0]) if minimizing else solver.maximize(vector[0])
            status = solver.check()
            if status == z3.unsat:
                continue
            if status != z3.sat:
                raise RuntimeError(f'Unexpected optimization status {status}')
            optimum = goal.value()
            if z3.is_int_value(optimum):
                endpoints.append(Q(optimum.as_long()))
            elif z3.is_rational_value(optimum):
                endpoints.append(Q(optimum.numerator_as_long(), optimum.denominator_as_long()))
            else:
                raise ValueError('These readings do not have a bounded feasible concentration range.')
    if not lower or not upper:
        raise ValueError('No sample is consistent with the given measurement model.')
    return min(lower), max(upper)


def demo(rows: dict[int, Vector], designs: list[Channels]) -> None:
    baseline = (Q(3,5), Q(3,10), Q(1,5), Q(1,1000))
    epsilon = Q(1,1000)
    plus = tuple(mid + epsilon*offset for mid, offset in zip(baseline, FULL_WITNESS))
    minus = tuple(mid - epsilon*offset for mid, offset in zip(baseline, FULL_WITNESS))
    assert min(plus[:2] + minus[:2]) > 0
    readings = {channel: dot(row, baseline) for channel, row in rows.items()}
    readings[-1] = dot(rows[-1], minus)
    readings[0] = dot(rows[0], plus)
    for sample, outlier in ((plus, -1), (minus, 0)):
        assert {channel for channel, row in rows.items()
                if abs(readings[channel] - dot(row, sample)) > epsilon} == {outlier}
    expected_bounds = (minus[0], plus[0])
    for selected in [designs[0], tuple(rows)]:
        bounds = concentration_interval({channel: readings[channel] for channel in selected}, epsilon, rows)
        assert bounds == expected_bounds
    decimal_bounds = [Decimal(value.numerator) / Decimal(value.denominator) for value in expected_bounds]
    print('case error budget', epsilon, 'fault locations', -1, 0)
    print('case exact extrema', *expected_bounds, 'midpoint', sum(expected_bounds)/2)
    print('case decimal extrema', *(f'{value:.9f}' for value in decimal_bounds))
    reference_sample = (Q(5), Q(1), Q(0), Q(0))
    noise_free = {channel: dot(row, reference_sample) for channel, row in rows.items()}
    integer_bounds = concentration_interval(noise_free, Q(0), rows)
    assert integer_bounds == (Q(5), Q(5))
    print('noise-free integer control, all channels, exact extrema', *integer_bounds)


def main() -> None:
    assert z3.get_version() == (4, 15, 4, 0)
    rows = {channel: response(channel) for channel in GRID}
    catalog = bases(rows)
    widths = common_widths(rows, catalog)
    assert len(catalog) == 714 and len(widths) == 7800
    assert [key for key, width in widths.items() if width is None] == [SINGULAR]
    print('Z3', z3.get_version_string())
    print('four-channel contrasts', len(catalog), 'of', comb(13,4))
    print('common-channel radii certified by rational primal and dual witnesses', len(widths)-1)
    print('unbounded shared set', SINGULAR, 'null direction', tuple(str(value) for value in ALIAS))
    upper_queries = 0
    partition_count = 0
    nine_designs = []
    for size, (claimed, multiplicity) in RESULTS.items():
        best, winners, unbounded = None, [], 0
        for selected in combinations(rows, size):
            partition_count += 1
            shared = [widths[subset] for subset in combinations(selected, size-2)]
            if any(width is None for width in shared):
                unbounded += 1
                continue
            radius = max(shared)
            if best is None or radius < best:
                best, winners = radius, [selected]
            elif radius == best:
                winners.append(selected)
        assert (best, len(winners)) == (claimed, multiplicity)
        print(f'budget {size}: radius {best}; optimal designs {len(winners)}; infinite designs {unbounded}; first {winners[0]}')
        if size <= 9 or size == 13:
            for design in winners:
                check_selected_upper(design, rows, best)
                upper_queries += 1
        if size == 9:
            nine_designs = winners
            print('all optimal nine-channel sets', winners)
    assert RESULTS[8][0] > RESULTS[9][0] == RESULTS[13][0]
    assert partition_count == 5812 and upper_queries == 10
    print('all channel selections with budgets 6--13', partition_count)
    print('direct Z3 gap counterexample queries', upper_queries, 'UNSAT')
    print('eight-channel penalty versus full grid', RESULTS[8][0]-RESULTS[13][0])
    demo(rows, nine_designs)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization so that the certificate checks execute.')
    main()
