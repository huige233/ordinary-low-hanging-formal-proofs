"""Check the Werner cycle bounds using exact partial traces of coefficient matrices."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations


POSITIONS = ((0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0))
ONE = (Fraction(1), Fraction(0))
ZERO = (Fraction(0), Fraction(0))


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def multiply(left, right):
    real, imag = left
    other_real, other_imag = right
    return real * other_real - imag * other_imag, real * other_imag + imag * other_real


def times_real(value, number):
    return value[0] * number, value[1] * number


def norm(value):
    return value[0] ** 2 + value[1] ** 2


def coefficient_matrix(aligned, fixed, amplitudes):
    rows = [tuple(site[index] for site in aligned) + tuple(pair[0] for pair in fixed) for index in range(3)]
    cols = [tuple(site[index] for site in aligned) + tuple(pair[1] for pair in fixed) for index in range(3)]
    if len(set(rows)) != 3 or len(set(cols)) != 3:
        raise ValueError("The three codewords must be distinct.")
    return {(rows[row], cols[col]): value for (row, col), value in zip(POSITIONS, amplitudes, strict=True)}


def tensor_expectation(matrix):
    copies = len(next(iter(matrix))[0])
    answer = Fraction(0)
    sites = tuple(range(copies))
    for count in range(copies + 1):
        for trace in combinations(sites, count):
            keep = tuple(site for site in sites if site not in trace)
            partial = defaultdict(lambda: ZERO)
            for (row, col), value in matrix.items():
                if any(row[site] != col[site] for site in trace):
                    continue
                key = tuple(row[site] for site in keep), tuple(col[site] for site in keep)
                partial[key] = add(partial[key], value)
            answer += (-1) ** count * 2 ** (copies - count) * sum(map(norm, partial.values()))
    return answer


def determinant(amplitudes):
    small = dict(zip(POSITIONS, amplitudes, strict=True))
    answer = ZERO
    for ordering in permutations(range(3)):
        inversions = sum(ordering[left] > ordering[right] for left, right in combinations(range(3), 2))
        term = ONE
        for row, col in enumerate(ordering):
            term = multiply(term, small.get((row, col), ZERO))
        answer = add(answer, times_real(term, (-1) ** inversions))
    return answer


def check_code(aligned, fixed, amplitudes):
    assert determinant(amplitudes) == ZERO
    assert all(row != col for row, col in fixed)
    matrix = coefficient_matrix(aligned, fixed, amplitudes)
    actual = tensor_expectation(matrix)
    distances = tuple(sum(site[row] != site[col] for site in aligned) for row, col in POSITIONS[3:])
    edge = 2 ** len(fixed) * sum(2 ** dist * norm(amp) for dist, amp in zip(distances, amplitudes[3:], strict=True))
    deficit = edge - actual
    perimeter = sum(distances)
    assert actual >= edge - 2 ** len(fixed) * sum(map(norm, amplitudes[3:]))
    assert (actual >= edge if perimeter % 2 == 0 else 2 ** perimeter * deficit ** 3 <= edge ** 3)
    return distances, actual, edge


def real_amplitudes(values):
    return tuple((Fraction(value), Fraction(0)) for value in values)


def gaussian(numerators, denominator):
    return tuple(Fraction(value, denominator) for value in numerators)


def main():
    codes = (
        (((0, 1, 2),), ()),
        (((0, 1, 2), (0, 1, 2)), ()),
        (((0, 1, 2), (0, 0, 1)), ((0, 1),)),
        (((0, 1, 2), (0, 0, 1), (0, 0, 1), (0, 0, 1)), ()),
    )
    sample_centers = (
        real_amplitudes((1, 1, 1)),
        ((1, 1), (3, -1), (0, 2)),
        ((-2, 1), (0, -3), (1, 2)),
        (ZERO, (1, 2), (2, -1)),
    )
    comparisons = 0
    for aligned, fixed in codes:
        for centers in sample_centers:
            for permuted in permutations(centers):
                for phase in (1, -1):
                    edges = times_real(permuted[0], phase), permuted[1], times_real(permuted[2], -phase)
                    check_code(aligned, fixed, centers + edges)
                    comparisons += 1
    print(f"Werner: {comparisons} exact partial-trace checks across four codes")
    witnesses = (
        (0, real_amplitudes((1, 1, 1, 1, 1, -1)), (3, 6)),
        (1, real_amplitudes((1, 1, -2, 1, 1, 2)), (24, 24)),
        (3, real_amplitudes((1, 1, -1, 2)) + (gaussian((1, 1), 2), gaussian((1, -1), 2)), (21, 24)),
        (0, real_amplitudes((1, 1, 0, 0, 0, 0)), (0, 0)),
    )
    for index, amplitudes, expected in witnesses:
        distances, value, energy = check_code(*codes[index], amplitudes)
        assert (value, energy) == expected
        ratio = value / energy if energy else "undefined"
        print(f"Werner: distances={distances}, Q={value}, edge_energy={energy}, Q/E={ratio}")


if __name__ == "__main__":
    main()
