"""Check signed tick sequences by exact polynomial division and chronological switches."""

from itertools import product


def polynomial_null(signs, phases):
    coefficients = list(signs)
    for shift in (phases, phases, 1):
        if len(coefficients) <= shift:
            return False
        quotient = [0] * (len(coefficients) - shift)
        for top in range(len(coefficients) - 1, shift - 1, -1):
            quotient[top - shift] = coefficients[top]
            coefficients[top - shift] += coefficients[top]
        if any(coefficients[:shift]):
            return False
        coefficients = quotient
    return True


def moments_null(signs, phases):
    for phase in range(phases):
        row = signs[phase::phases]
        if sum(row) or sum(round_number * sign for round_number, sign in enumerate(row)):
            return False
    return sum(tick**2 * sign for tick, sign in enumerate(signs)) == 0


def switches(signs):
    return tuple(tick for tick in range(1, len(signs)) if signs[tick] != signs[tick - 1])


def main():
    for phases in range(1, 5):
        for ticks in range(1, 13):
            found = any(polynomial_null(signs, phases) for signs in product((-1, 1), repeat=ticks))
            blocks, remainder = divmod(ticks, 4 * phases)
            predicted = remainder == 0 and (blocks >= 2 or blocks == 1 and phases % 2 == 0)
            assert found == predicted, (phases, ticks)

    rows = [row for row in product((-1, 1), repeat=8)
            if sum(row) == 0 and sum(time * sign for time, sign in enumerate(row)) == 0]
    counts = []
    for phases in range(1, 5):
        schedules = []
        for interleaved in product(rows, repeat=phases):
            signs = tuple(sign for clock_round in zip(*interleaved) for sign in clock_round)
            cancels = polynomial_null(signs, phases)
            assert cancels == moments_null(signs, phases)
            if cancels:
                schedules.append(signs)
        smallest = min(len(switches(signs)) for signs in schedules)
        best = [signs for signs in schedules if len(switches(signs)) == smallest]
        assert smallest == 5 and len(best) == 2
        assert best[0] == tuple(-sign for sign in best[1])
        assert switches(best[0]) == tuple(phases * index for index in (1, 3, 4, 5, 7))
        if phases == 3:
            assert len(schedules) == 56
        counts.append(len(schedules))
    print(f"PASS pulse | q=1..4, 48 short lengths | eight-round counts {counts} | "
          "two 5-switch optima each | q=3 switches at 3,9,12,15,21")


if __name__ == "__main__":
    main()
