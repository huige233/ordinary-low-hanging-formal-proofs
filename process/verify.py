"""Replay the exact algebra and quench-schedule certificates."""

from fractions import Fraction
from importlib.metadata import version
from math import isclose
import z3

from design import plan


def require(condition, description):
    if not condition:
        raise ValueError(description)


def z3_checks():
    records = []

    def query(label, formula, expected=z3.unsat, logic="QF_NRA"):
        solver = z3.SolverFor(logic)
        solver.add(formula)
        result = solver.check()
        require(result == expected, f"{label}: expected {expected}; got {result}")
        records.append((label, str(result).upper()))

    def yield_at(survival):
        return survival * (1 - survival)

    survival, endpoint, other = z3.Reals("survival endpoint other")
    lower, upper, clock, later, time, jitter = z3.Reals("lower upper clock later time jitter")
    root_equation = endpoint**3 + endpoint == 1
    root_case = z3.And(endpoint > z3.Q(1, 2), endpoint < 1, root_equation)
    query("worst-loss quadratic superlevel interval",
          z3.And(endpoint >= z3.Q(1, 2),
                 (yield_at(survival) >= yield_at(endpoint)) !=
                 z3.And(survival >= 1 - endpoint, survival <= endpoint)))
    query("single-clock peak cap", yield_at(survival) > z3.Q(1, 4))
    query("equal endpoint yields iff cubic for S=3",
          z3.And(endpoint > z3.Q(1, 2), endpoint < 1,
                 (yield_at(endpoint) == yield_at(endpoint**3)) != root_equation))
    query("existence of the physical cubic root", root_case, z3.sat)
    query("uniqueness of the physical cubic root",
          z3.And(root_case, other > z3.Q(1, 2), other < 1,
                 other**3 + other == 1, other != endpoint))
    root_low, root_high = z3.Q(6823278038, 10**10), z3.Q(6823278039, 10**10)
    query("rational isolation of the physical cubic root",
          z3.And(root_case, z3.Or(endpoint <= root_low, endpoint >= root_high)))
    yield_low, yield_high = z3.Q(2167565719, 10**10), z3.Q(2167565720, 10**10)
    query("rational isolation of the minimax yield",
          z3.And(root_case, z3.Or(yield_at(endpoint) <= yield_low, yield_at(endpoint) >= yield_high)))
    query("seven-aliquot optimum falls below the 22 percent specification",
          z3.And(root_case, yield_at(endpoint) >= z3.Q(11, 50)))
    for start in (1, 2, 4):
        exposure = jitter * clock * z3.Q(5, 4 * start)
        query(f"design clock [{start},{2*start}] stays in scaled exposure [1,3]",
              z3.And(z3.Q(4, 5) <= jitter, jitter <= z3.Q(6, 5), clock >= start,
                     clock <= 2*start, z3.Or(exposure < 1, exposure > 3)))
    query("strictly narrower protected band cannot contain two witness speeds",
          z3.And(lower > 0, upper < 3*lower, clock > 0, later >= 2*clock, time > 0,
                 z3.Q(4, 5)*time*clock >= lower, z3.Q(6, 5)*time*later <= upper))
    query("singleton rate cannot be protected beyond timer width",
          z3.And(lower > 0, upper < z3.Q(3, 2)*lower, time > 0, clock > 0,
                 z3.Q(4, 5)*time*clock >= lower, z3.Q(6, 5)*time*clock <= upper))
    for count, expected in ((6, z3.unsat), (7, z3.unsat), (8, z3.sat)):
        labels = z3.IntVector(f"witness_{count}", count)
        domain = [z3.And(-1 <= label, label < 4) for label in labels]
        quotas = [z3.Sum([z3.If(label == site, 1, 0) for label in labels]) >= 2 for site in range(4)]
        query(f"{count} aliquots can give two copies to each of four distinct witnesses",
              z3.And(*(domain + quotas)), expected, "QF_LIA")
    query("eight-aliquot rational design covers an entire normalized cell",
          z3.And(clock >= 1, clock <= z3.Q(9, 5), jitter >= z3.Q(4, 5),
                 jitter <= z3.Q(6, 5),
                 z3.Or(jitter*clock/2 < z3.Q(2, 5), jitter*clock/2 > z3.Q(27, 25))))
    return records


def negative_exp_enclosure(exposure):
    total = term = Fraction(1)
    for degree in range(1, 19):
        term *= -exposure / degree
        total += term
        if degree == 17:
            lower_sum = total
    require(0 < lower_sum <= total < 1, "invalid exponential enclosure")
    return lower_sum, total


def main():
    require(version("z3-solver") == "4.15.4.0" and z3.get_version()[:3] == (4, 15, 4),
            "expected z3-solver 4.15.4.0")
    records = z3_checks()
    for label, result in records:
        print(f"{result:5s}  {label}")
    for exposure in (Fraction(2, 5), Fraction(27, 25)):
        lo, hi = negative_exp_enclosure(exposure)
        bound = lo*(1-hi)
        require(bound > Fraction(11, 50), "22 percent certificate failed")
        print(f"EXACT  x={exposure}, degree 17/18 Taylor bounds give B > 11/50")
    require(Fraction(9, 5)**4 > 8, "four-cell coverage of [1,8] failed")
    print("EXACT  (9/5)^4 = 6561/625 > 8")
    for count in (6, 7):
        guarantee, copies, times, spare = plan(count, 1, 1, 8, 0.8, 1.2)
        require(copies == 2 and len(times) == 3 and spare == count-6, "design allocation failed")
        require(isclose(guarantee, 0.21675657195125128, abs_tol=1e-14, rel_tol=0), "yield mismatch")
    print("DESIGN N=6 and N=7 both give 0.216756571951, with two samples at each of three times")
    print(f"Z3 {len(records)} queries: {sum(value == 'UNSAT' for _, value in records)} UNSAT, "
          f"{sum(value == 'SAT' for _, value in records)} SAT")


if __name__ == "__main__":
    main()
