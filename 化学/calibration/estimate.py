"""Bound oxyhemoglobin concentration from absorbances and one possible bad wavelength."""

import argparse
from fractions import Fraction

from z3 import Optimize, RealVal, Reals, Sum, sat, unsat

from verify import read_table


def estimate(observations, epsilon):
    wavelengths, rows = read_table()
    table = dict(zip(wavelengths, rows))
    parameters = Reals('oxy_uM deoxy_uM baseline baseline_per_nm')
    bands = {}
    for wave, absorbance in observations.items():
        signal = Sum([RealVal(str(coefficient)) * parameter for coefficient, parameter in zip(table[wave], parameters)])
        bands[wave] = (signal >= RealVal(str(absorbance - epsilon)), signal <= RealVal(str(absorbance + epsilon)))
    intervals = []
    for omitted in observations:
        conditions = [parameters[0] >= 0, parameters[1] >= 0]
        for wave, constraints in bands.items():
            if wave != omitted:
                conditions.extend(constraints)
        endpoints = []
        for maximize in (False, True):
            solver = Optimize()
            solver.add(*conditions)
            objective = solver.maximize(parameters[0]) if maximize else solver.minimize(parameters[0])
            status = solver.check()
            if status == unsat and not endpoints:
                break
            if status != sat:
                raise RuntimeError(f'Undecided linear problem: {status}')
            endpoints.append(Fraction(str(objective.value())))
        if endpoints:
            intervals.append(tuple(endpoints))
    return intervals


def example():
    wavelengths, rows = read_table()
    errors = {540: -1, 544: 1, 548: 0, 564: 1, 576: -1, 580: 300, 584: 0, 588: 1}
    return {wave: 5 * row[0] + 3 * row[1] + Fraction(1, 100) + Fraction(wave - 564, 10_000) + Fraction(errors[wave], 1000)
            for wave, row in zip(wavelengths, rows) if wave in errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--epsilon', type=Fraction, default=Fraction(1, 1000), help='maximum absolute absorbance error on good channels')
    parser.add_argument('--example', action='store_true', help='synthetic 5 µM oxy and 3 µM deoxy solution with one bad reading')
    parser.add_argument('data', nargs='*', metavar='nm=absorbance')
    args = parser.parse_args()
    if args.epsilon < 0 or (args.example and args.data):
        parser.error('Supply a nonnegative error and either --example or measured readings')
    if args.example:
        observations = example()
        print('Synthetic absorbances:', ' '.join(f'{wave}={float(value):.7f}' for wave, value in observations.items()))
    else:
        try:
            pairs = [word.split('=', 1) for word in args.data]
            observations = {int(wave): Fraction(value) for wave, value in pairs}
        except (ValueError, ZeroDivisionError):
            parser.error('Readings must be wavelength=decimal or wavelength=fraction')
        if len(observations) != len(args.data) or len(observations) < 6 or not set(observations) <= set(read_table()[0]):
            parser.error('Use 6 to 13 distinct calibrated wavelengths from 540 to 588 nm in steps of 4 nm')
    intervals = estimate(observations, args.epsilon)
    if not intervals:
        print('No compatible mixture at the supplied error budget.')
        return
    bottom = min(lower for lower, _ in intervals)
    top = max(upper for _, upper in intervals)
    if args.example and args.epsilon == Fraction(1, 1000):
        assert bottom <= 5 <= top and 0 < (top - bottom) / 2 <= Fraction(121540000, 541841617)
    print(f'Feasible concentration hull (µM): [{bottom}, {top}]')
    print(f'Oxyhemoglobin estimate: {float((bottom + top) / 2):.7f} µM, conditional radius {float((top - bottom) / 2):.7f} µM')


if __name__ == '__main__':
    main()
