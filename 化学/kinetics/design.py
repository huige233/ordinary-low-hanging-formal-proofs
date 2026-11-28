"""Calculate the four-read minimax design and check exact bounded-error observations."""

import argparse
from fractions import Fraction
import math

import z3
from z3.z3num import Numeral, RealVar, isolate_roots


def slow_term(retention):
    return 1 + retention


def fast_term(retention):
    return (1 + retention**2)**2


def quarter_denominator(retention):
    return slow_term(retention) + 3 * fast_term(retention)


def three_quarters_denominator(retention):
    return 3 * slow_term(retention) + fast_term(retention)


def corner_polynomial(retention):
    return (three_quarters_denominator(retention**2)
            - retention**2 * (1 + retention)**3 * quarter_denominator(retention))


def peak_polynomial(retention):
    return (8 - 17*retention - 12*retention**2 - 6*retention**3
            - 2*retention**4 - retention**5)


def worst_radius(retention):
    denominator = max(quarter_denominator(retention), three_quarters_denominator(retention))
    return 3 * retention**2 * (1-retention)**3 / (16 * denominator)


def roots_in_unit_interval(polynomial):
    expression = z3.simplify(polynomial(RealVar(0)), som=True)
    return [root for root in isolate_roots(expression) if Numeral(0) < root < Numeral(1)]


def box_contains_single(readings, epsilon):
    baseline, amplitude, ratio = z3.Reals("baseline amplitude ratio")
    models = z3.SolverFor("QF_NRA")
    models.add(baseline >= 0, amplitude >= 0, ratio >= 0, ratio <= 1)
    fraction = lambda value: z3.Q(value.numerator, value.denominator)
    prediction = baseline + amplitude
    for index, reading in enumerate(readings):
        if index:
            prediction = baseline + amplitude * ratio**index
        models.add(prediction >= fraction(reading - epsilon),
                   prediction <= fraction(reading + epsilon))
    status = models.check()
    if status == z3.unknown:
        raise RuntimeError(models.reason_unknown())
    return status == z3.sat


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    design = commands.add_parser("design", help="print optimal schedule and signal error budget")
    design.add_argument("k0", type=float, help="lower bound of slow rate in inverse time units")
    design.add_argument("signal_scale", type=float, help="guaranteed minimum total initial decay amplitude")
    decision = commands.add_parser("readings", help="test whether an error box contains a single exponential")
    decision.add_argument("epsilon", type=Fraction, help="absolute error bound, decimal or fraction")
    decision.add_argument("values", type=Fraction, nargs=4, help="four equally spaced readings in chronological order")
    args = parser.parse_args()
    if args.command == "readings":
        if args.epsilon < 0:
            parser.error("epsilon must be nonnegative")
        fits = box_contains_single(args.values, args.epsilon)
        print("compatible with a single exponential" if fits else "single exponential excluded at this absolute error")
        return
    if not all(math.isfinite(value) and value > 0 for value in (args.k0, args.signal_scale)):
        parser.error("k0 and signal_scale must be positive finite numbers")
    optimal, = roots_in_unit_interval(corner_polynomial)
    retention = float(optimal.approx(16).as_fraction())
    gap = -math.log(retention) / args.k0
    margin = float(worst_radius(optimal).approx(16).as_fraction()) * args.signal_scale
    print("read at " + ", ".join(format(index*gap, ".10g") for index in range(4)))
    print(f"sharp symmetric absolute error threshold ≈ {margin:.10g} (guarantee requires strict inequality)")


if __name__ == "__main__":
    main()
