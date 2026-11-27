"""Replay the algebraic certificate for four-read model discrimination and design."""

import argparse
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from importlib.metadata import version
from io import StringIO
from pathlib import Path

import z3
from z3.z3num import Numeral

from design import (corner_polynomial, fast_term, peak_polynomial, quarter_denominator,
                    roots_in_unit_interval, slow_term, three_quarters_denominator, worst_radius)


COUNTS = Counter()


def check(name, constraints, expected=z3.unsat):
    solver = z3.SolverFor("QF_NRA")
    solver.add(*[z3.simplify(constraint, som=True) for constraint in constraints])
    status = solver.check()
    if status != expected:
        raise RuntimeError(f"{name}: expected {expected}, obtained {status}")
    COUNTS[str(status)] += 1
    print(f"{str(status).upper():5}  {name}")


def prove(name, statement, *hypotheses):
    check(name, [*hypotheses, z3.Not(statement)])


def fit_certificate():
    slow, fast, first, second = z3.Reals("slow fast first second")
    readings = [first + second] + [first*slow**i + second*fast**i for i in (1, 2, 3)]
    drops = [readings[i] - readings[i + 1] for i in range(3)]
    first_drop, middle_drop, last_drop = drops
    assumptions = [first > 0, second > 0, slow > fast, fast > 0, slow < 1]
    prove("positive channels give strictly decreasing positive drops",
          z3.And(first_drop > middle_drop, middle_drop > last_drop, last_drop > 0), *assumptions)
    hankel = first_drop*last_drop - middle_drop**2
    prove("rank defect equals product of drop weights and squared rate separation",
          hankel == first*second*(1-slow)*(1-fast)*(slow-fast)**2)
    prove("reciprocal noise radius splits into two positive fast-retention terms",
          first_drop+2*middle_drop+last_drop == first*(1-slow)*(1+slow)**2+second*(1-fast)*(1+fast)**2)
    other = z3.Real("larger_fast_retention")
    prove("both reciprocal-radius terms strictly rise as the fast channel approaches the slow one",
          z3.And((1-fast)*(slow-fast)**2 > (1-other)*(slow-other)**2,
                 (1+other)**2*(slow-fast)**2 > (1+fast)**2*(slow-other)**2),
          fast >= 0, fast < other, other < slow, slow < 1)
    prove("physical minimum over every fast rate at least twice the slow rate occurs at the lower bound",
          (slow-fast)**2*(1-fast)*(first*(1-slow)*(1+slow)**2 + second*(1-slow**2)*(1+slow**2)**2)
          > (slow-slow**2)**2*(1-slow**2)*(first*(1-slow)*(1+slow)**2 + second*(1-fast)*(1+fast)**2),
          first > 0, second > 0, slow > 0, slow < 1, fast >= 0, fast < slow**2)
    first_drop, middle_drop, last_drop = z3.Reals("first_drop middle_drop last_drop")
    assumptions = [first_drop > middle_drop, middle_drop > last_drop, last_drop > 0,
                   first_drop*last_drop > middle_drop**2]
    total = first_drop + 2*middle_drop + last_drop
    defect = first_drop*last_drop - middle_drop**2
    twice_radius = z3.Real("twice_radius")
    ratio = z3.Real("optimal_ratio")
    fit = [*assumptions, total*twice_radius == defect,
           (first_drop+middle_drop)*ratio == middle_drop+last_drop]
    prove("corrected first drop positive and fitted ratio interior", z3.And(
        twice_radius > 0, first_drop > twice_radius, ratio > 0, ratio < 1), *fit)
    prove("alternating correction turns the three drops into a geometric progression", z3.And(
        middle_drop+twice_radius == (first_drop-twice_radius)*ratio,
        last_drop-twice_radius == (middle_drop+twice_radius)*ratio), *fit)
    upper, lower = z3.Reals("upper lower")
    yzero, yone, ytwo, ythree = readings
    spread = (yzero-yone)-(ytwo-ythree)
    common = yzero-ytwo
    baseline_numerator = spread*(yzero+yone) - common**2
    prove("offset certificate for positive two-channel profiles",
          baseline_numerator == first*second*(1+slow)*(1+fast)*(slow-fast)**2)
    baseline, amplitude, datum = z3.Reals("fitted_baseline fitted_amplitude first_observation")
    spread, common = first_drop-last_drop, first_drop+middle_drop
    prove("alternating fit extrapolates to the specified baseline numerator",
          2*baseline*spread == spread*(2*datum-first_drop)-common**2,
          *fit, amplitude*(1-ratio) == first_drop-twice_radius, baseline == datum-twice_radius/2-amplitude)
    model_drop, best_drop, model_ratio, best_ratio = z3.Reals("mono_drop best_drop mono_ratio best_ratio")
    prove("strict improvement would force two incompatible crossings of geometric drops",
          z3.Not(z3.And(model_drop > best_drop, model_drop*model_ratio < best_drop*best_ratio,
                        model_drop*model_ratio**2 > best_drop*best_ratio**2)),
          model_drop >= 0, best_drop > 0, model_ratio >= 0, model_ratio <= 1, best_ratio > 0, best_ratio < 1)
    residuals = z3.Reals("residual0 residual1 residual2 residual3")
    radius = z3.Real("radius")
    gains = [radius-residuals[0], -radius-residuals[1], radius-residuals[2], -radius-residuals[3]]
    prove("a strictly smaller uniform error requires alternating strict drop comparisons",
          z3.And(gains[0]-gains[1] > 0, gains[1]-gains[2] < 0, gains[2]-gains[3] > 0),
          radius > 0, *(z3.And(error > -radius, error < radius) for error in residuals))
    error_one, error_two, distance, epsilon = z3.Reals("error_one error_two distance epsilon")
    prove("overlap implies coordinate distance at most twice the error bound",
          z3.And(distance >= -2*epsilon, distance <= 2*epsilon),
          distance == error_one-error_two, error_one <= epsilon, error_one >= -epsilon,
          error_two <= epsilon, error_two >= -epsilon)
    prove("coordinate midpoint realizes half the maximum discrepancy",
          z3.And((upper+lower)/2-upper == (lower-upper)/2,
                 (upper+lower)/2-lower == (upper-lower)/2))


def design_certificate():
    point, fraction = z3.Reals("point fraction")
    unit = [point > 0, point < 1]
    numerator = point**2*(1-point)**3
    aterm = slow_term(point)
    bterm = fast_term(point)
    slow_drop = fraction*(1-point)
    fast_drop = (1-fraction)*(1-point**2)
    defect = slow_drop*fast_drop*(point-point**2)**2
    drop_sum = slow_drop*(1+point)**2 + fast_drop*(1+point**2)**2
    combined = fraction*aterm + (1-fraction)*bterm
    prove("rate ratio two reduces the normalized noise radius to a rational function",
          defect*combined == fraction*(1-fraction)*numerator*drop_sum)
    quarter = quarter_denominator(point)
    three_quarters = three_quarters_denominator(point)
    parameter_box = [*unit, fraction >= z3.Q(1,4), fraction <= z3.Q(3,4)]
    prove("endpoint p=1/4 minimizes the radius when the fast coefficient is larger",
          4*fraction*(1-fraction)*quarter >= 3*combined, *parameter_box, bterm >= aterm)
    prove("endpoint p=3/4 minimizes the radius when the slow coefficient is larger",
          4*fraction*(1-fraction)*three_quarters >= 3*combined, *parameter_box, bterm <= aterm)
    prove("endpoint reciprocal forms and crossover agree", z3.And(
        quarter-three_quarters == 2*point*(point**3+2*point-1),
        4*combined == quarter), fraction == z3.Q(1,4))
    prove("three-quarters endpoint attains its bound", 4*combined == three_quarters,
          fraction == z3.Q(3,4))
    quarter_slope = 8 - 19*point - 4*point**2 - 18*point**3 - 6*point**4 - 3*point**5
    three_quarters_slope = peak_polynomial(point)
    multiplier = point*(1-point)**2
    derivative_numerator = multiplier*(2-5*point)
    derivative_quarter = 1+12*point+12*point**3
    derivative_three_quarters = 3+4*point+4*point**3
    prove("quarter branch derivative factors exactly",
          derivative_numerator*quarter - numerator*derivative_quarter == multiplier*quarter_slope)
    prove("three-quarters branch derivative factors exactly",
          derivative_numerator*three_quarters - numerator*derivative_three_quarters == multiplier*three_quarters_slope)
    compare = z3.Real("compare")
    prove("active quarter branch is strictly decreasing", quarter_slope < 0, *unit, bterm >= aterm)
    prove("peak polynomial strictly decreases on the retention interval",
          peak_polynomial(point) > peak_polynomial(compare), *unit, point < compare, compare < 1)
    prove("three-quarters branch covers the low-retention side of the peak",
          aterm > bterm, *unit, three_quarters_slope >= 0)
    prove("competing corners use different mixture fractions in the crossing bracket", z3.And(
        fast_term(point) > slow_term(point), fast_term(point**2) < slow_term(point**2),
        peak_polynomial(point) < 0, peak_polynomial(point**2) > 0),
        point >= z3.Q(48, 100), point <= z3.Q(49, 100))
    prove("corner equality reduces to the polynomial without extraneous positive factors",
          numerator*three_quarters_denominator(point**2)
          - point**4*(1-point**2)**3*quarter == numerator*corner_polynomial(point))
    prove("explicit degree-nine polynomial agrees with the corner factor", corner_polynomial(point) ==
          4-point**2-13*point**3-19*point**4-25*point**5-22*point**6
          -15*point**7-8*point**8-3*point**9)


def certify_global_optimum():
    candidate, competitor, interior = z3.Reals("candidate competitor interior")
    window = [candidate > z3.Q(48,100), candidate < z3.Q(49,100), corner_polynomial(candidate) == 0]
    numerator = lambda value: value**2*(1-value)**3
    scale = numerator(candidate)
    denominator = quarter_denominator(candidate)
    prove("every larger design loses already at the slow-rate endpoint",
          numerator(competitor)*denominator < scale*quarter_denominator(competitor),
          *window, competitor > candidate, competitor < 1)
    prove("every smaller design loses already at the fast-rate endpoint",
          numerator(competitor**2)*denominator < scale*three_quarters_denominator(competitor**2),
          *window, competitor > 0, competitor < candidate)
    prove("all allowed rates at optimum reach the required lower bound for p=1/4",
          numerator(interior)*denominator >= scale*quarter_denominator(interior),
          *window, interior >= candidate**2, interior <= candidate)
    prove("all allowed rates at optimum reach the required lower bound for p=3/4",
          numerator(interior)*denominator >= scale*three_quarters_denominator(interior),
          *window, interior >= candidate**2, interior <= candidate)


def isolate_design():
    optimal, = roots_in_unit_interval(corner_polynomial)
    peak, = roots_in_unit_interval(peak_polynomial)
    if not (Numeral("0.48972796") < optimal < Numeral("0.48972797")
            and Numeral("0.36018") < peak < Numeral("0.36019") and optimal**2 < peak < optimal):
        raise RuntimeError("unexpected roots or order")
    print("ROOT   unique interior degree-nine optimum in (0.48972796, 0.48972797)")
    print("ROOT   unique single-retention peak in (0.36018, 0.36019)")
    margin = worst_radius(optimal)
    if not (margin == worst_radius(optimal**2)
            and Numeral("0.00097925269") < margin < Numeral("0.00097925271")):
        raise RuntimeError("incorrect equality or design radius enclosure")
    print("EXACT  two unlike corners attain identical noise radius in (0.00097925269, 0.00097925271)")


def calibrated_example():
    readings = [Fraction(4, 5)**i + Fraction(1, 5)**i for i in range(4)]
    fitted = [Fraction(81, 175) + Fraction(1331, 875)*Fraction(4,11)**i for i in range(4)]
    if [reading-estimate for reading, estimate in zip(readings, fitted)] != [Fraction(2,125)*(-1)**i for i in range(4)]:
        raise RuntimeError("calibration fit is not alternating")
    baseline, amplitude, ratio = z3.Reals("baseline amplitude ratio")
    domain = [baseline >= 0, amplitude >= 0, ratio >= 0, ratio <= 1]
    predicted = [baseline+amplitude] + [baseline+amplitude*ratio**i for i in (1, 2, 3)]
    exact_data = [z3.Q(value.numerator, value.denominator) for value in readings]
    radius = z3.Q(2,125)
    errors = [y-model for y, model in zip(exact_data, predicted)]
    check("calibration has no fit at strict radius 2/125", [*domain, *(z3.Abs(error) < radius for error in errors)])
    check("calibration fit attains the closed radius 2/125", [*domain, *(z3.Abs(error) <= radius for error in errors)], z3.sat)
    observed = z3.Reals("observed0 observed1 observed2 observed3")
    errors = [z3.Abs(datum-estimate) for datum, y, model in zip(observed, exact_data, predicted) for estimate in (y, model)]
    check("calibration noise boxes disjoint for strict radius 1/125", [*domain, *(value < radius/2 for value in errors)])
    check("calibration noise boxes meet at closed radius 1/125", [*domain, *(value <= radius/2 for value in errors)], z3.sat)


def main():
    package = version("z3-solver")
    if package != "4.15.4.0" or z3.get_version() != (4,15,4,0):
        raise RuntimeError(f"expected z3-solver 4.15.4.0, found {package} / {z3.get_version()}")
    print(f"four-read kinetics | z3-solver {package}")
    fit_certificate()
    design_certificate()
    certify_global_optimum()
    isolate_design()
    calibrated_example()
    print(f"TOTAL  {COUNTS['unsat']} UNSAT, {COUNTS['sat']} SAT, two exact univariate root isolations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-record", action="store_true", help="store an exact copy of the successful output")
    if parser.parse_args().write_record:
        captured = StringIO()
        with redirect_stdout(captured):
            main()
        text = captured.getvalue()
        log = Path(__file__).resolve().parent / "records" / "verify.txt"
        log.parent.mkdir(exist_ok=True)
        log.write_text(text, encoding="utf-8")
        print(text, end="")
    else:
        main()
