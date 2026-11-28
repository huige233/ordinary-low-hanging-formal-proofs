"""Certify wavelength budgets using the tabulated two-component spectra in water."""

import argparse
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from z3 import Abs, AtLeast, RealVal, Reals, Solver, Sum, sat, unsat


TABLE = Path(__file__).with_name('prahl-540-588.txt')
SOURCE = 'https://omlc.org/spectra/hemoglobin/summary.html'


def read_table():
    records = [line.split() for line in TABLE.read_text().splitlines()[1:]]
    wavelengths = [int(row[0]) for row in records]
    if wavelengths != list(range(540, 589, 4)):
        raise ValueError('Expected 13 calibrated wavelengths from 540 through 588 nm')
    rows = [
        (Fraction(oxy) / 10**6, Fraction(deoxy) / 10**6, Fraction(1), Fraction(wave))
        for wave, oxy, deoxy in records
    ]
    return wavelengths, rows


def confirm_source(wavelengths, rows):
    import re
    from urllib.request import Request, urlopen

    with urlopen(Request(SOURCE, headers={'User-Agent': 'spectral-calibration-replay'}), timeout=30) as response:
        text = response.read().decode()
    triples = re.findall(r'^\s*(\d+)\s+([\d.]+)\s+([\d.]+)\s*$', text, re.MULTILINE)
    reference = {int(wave): (Fraction(oxy), Fraction(deoxy)) for wave, oxy, deoxy in triples}
    assert all(reference[wave] == (row[0] * 10**6, row[1] * 10**6) for wave, row in zip(wavelengths, rows))
    print('All 26 tabulated extinction coefficients agree with', SOURCE)


def inverse(matrix):
    size = len(matrix)
    extended = [list(row) + [Fraction(index == column) for column in range(size)] for index, row in enumerate(matrix)]
    for column in range(size):
        pivot = next((index for index in range(column, size) if extended[index][column]), None)
        if pivot is None:
            return None
        extended[column], extended[pivot] = extended[pivot], extended[column]
        multiple = extended[column][column]
        extended[column] = [entry / multiple for entry in extended[column]]
        for index, row in enumerate(extended):
            if index != column and row[column]:
                multiple = row[column]
                extended[index] = [entry - multiple * basis for entry, basis in zip(row, extended[column])]
    return [row[size:] for row in extended]


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def bitmask(indices):
    return sum(1 << index for index in indices)


def certify_clean_subsets(rows):
    target = (1, 0, 0, 0)
    sharp = {}
    for basis in combinations(range(len(rows)), 4):
        basis_rows = [rows[index] for index in basis]
        inverted = inverse(basis_rows)
        if inverted is None:
            continue
        contrast = inverted[0]
        assert tuple(dot(contrast, column) for column in zip(*basis_rows)) == target
        upper = sum(map(abs, contrast))
        signs = [([1] if value > 0 else [-1] if value < 0 else [-1, 1]) for value in contrast]
        basis_mask = bitmask(basis)
        for signed_readings in product(*signs):
            witness = tuple(dot(line, signed_readings) for line in inverted)
            assert witness[0] == upper
            good_rows = bitmask(index for index, row in enumerate(rows) if abs(dot(row, witness)) <= 1)
            assert good_rows & basis_mask == basis_mask
            optional = good_rows ^ basis_mask
            extension = optional
            while True:
                subset = basis_mask | extension
                assert sharp.setdefault(subset, upper) == upper
                if extension == 0:
                    break
                extension = (extension - 1) & optional
    return sharp


def designs(wavelengths, sharp):
    results = {}
    for budget in range(6, len(wavelengths) + 1):
        scored = []
        for chosen in combinations(range(len(wavelengths)), budget):
            selected = bitmask(chosen)
            error = max(sharp[selected ^ bitmask(pair)] for pair in combinations(chosen, 2))
            scored.append((error, chosen))
        best = min(error for error, _ in scored)
        winners = [chosen for error, chosen in scored if error == best]
        results[budget] = (best, winners)
        sample = [wavelengths[index] for index in winners[0]]
        print(f'{budget} channels | {len(scored)} designs | C={best} | ties={len(winners)} | first={sample}')
    return results


def check_extremum(rows, chosen, bound):
    variables = Reals('target interferent offset slope')
    responses = [Sum([RealVal(str(entry)) * value for entry, value in zip(rows[index], variables)]) for index in chosen]
    solver = Solver()
    solver.add(AtLeast(*[Abs(response) <= 1 for response in responses], len(chosen) - 2))
    solver.push()
    solver.add(variables[0] > RealVal(str(bound)))
    assert solver.check() == unsat
    solver.pop()
    solver.add(variables[0] == RealVal(str(bound)))
    assert solver.check() == sat


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-source', action='store_true', help='also compare the 26 published entries with the live OMLC table')
    args = parser.parse_args()
    wavelengths, rows = read_table()
    if args.check_source:
        confirm_source(wavelengths, rows)
    sharp = certify_clean_subsets(rows)
    required = {mask for mask in range(1 << len(rows)) if 4 <= mask.bit_count() <= len(rows) - 2}
    assert required <= sharp.keys()
    print('Clean subsets with matching rational lower and upper certificates:', len(required))
    results = designs(wavelengths, sharp)
    full, _ = results[13]
    first = min(budget for budget, (error, _) in results.items() if error == full)
    assert first == 8 and full == Fraction(121540000000, 541841617)
    assert results[7][0] == Fraction(33280000000, 143657073) > full
    assert len(results[8][1]) == 18
    for budget in sorted({first - 1, first, 13}):
        error, winners = results[budget]
        check_extremum(rows, winners[0], error)
        print(f'{budget}-channel displayed design: target above reported bound UNSAT; equality SAT')
    print(f'First budget equal to all 13: {first}; error at 0.001 absorbance = {full / 1000} micromolar ({float(full / 1000):.8f})')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization so that the certificate checks execute.')
    main()
