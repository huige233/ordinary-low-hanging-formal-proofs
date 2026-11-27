"""Plan independent quench times for the two-step batch model."""

import argparse
import math


def plan(samples, failures, slow, fast, earliest, latest):
    if not isinstance(samples, int) or not isinstance(failures, int) or not 0 <= failures < samples:
        raise ValueError("counts must be integers satisfying 0 <= failures < samples")
    if not all(math.isfinite(value) and value > 0 for value in (slow, fast, earliest, latest)):
        raise ValueError("rates and timing multipliers must be finite and positive")
    if slow > fast or earliest > latest:
        raise ValueError("each lower limit must be at most its upper limit")
    copies = failures + 1
    groups, spare = divmod(samples, copies)
    log_step = (math.log(fast) - math.log(slow)) / groups
    log_span = (math.log(latest) - math.log(earliest)) + log_step
    if log_span == 0:
        left_time = math.log(2)
        guarantee = 0.25
    else:
        low = -log_span - 1
        high = math.log(math.log(2))
        for _ in range(100):
            midpoint = (low + high) / 2
            candidate = math.exp(midpoint)
            residual = -math.expm1(-candidate)
            if residual == 0:
                low = midpoint
                continue
            if log_span + midpoint < math.log(-math.log(residual)):
                low = midpoint
            else:
                high = midpoint
        left_time = math.exp((low + high) / 2)
        if left_time == 0:
            raise ValueError("optimal exposure is below floating-point range")
        guarantee = math.exp(-left_time) * -math.expm1(-left_time)
    log_first = math.log(left_time) - math.log(earliest) - math.log(slow)
    times = [math.exp(log_first - index * log_step) for index in range(groups)]
    if not all(t > 0 and math.isfinite(t) for t in times):
        raise ValueError("a planned time is outside floating-point range")
    return guarantee, copies, times, spare


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--failures", type=int, default=1)
    parser.add_argument("--rates", type=float, nargs=2, default=[1, 8], metavar=("LOW", "HIGH"))
    parser.add_argument("--timing", type=float, nargs=2, default=[0.8, 1.2], metavar=("EARLY", "LATE"))
    args = parser.parse_args()
    try:
        guarantee, copies, times, spare = plan(args.samples, args.failures, *args.rates, *args.timing)
    except (ValueError, OverflowError) as error:
        parser.error(str(error))
    print(f"Worst-case intermediate fraction {guarantee:.12g}")
    for time in sorted(times):
        print(f"{copies} aliquot(s) at {time:.12g} time units")
    if spare:
        print(f"{spare} spare aliquot(s) may be quenched at any listed time")


if __name__ == "__main__":
    main()
