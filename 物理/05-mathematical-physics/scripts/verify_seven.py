"""Check the seven-position bound from exact partial traces and rank-two witnesses."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, permutations

from verify_quantum import ONE, ZERO, add, multiply, norm, real_amplitudes, tensor_expectation, times_real


CENTERS = ((0, 0), (1, 1), (2, 2))
EDGES = ((0, 1), (1, 2), (2, 0), (1, 0))
POSITIONS = CENTERS + EDGES
DISTINCT = (0, 1, 2)
CODES = (
    ("one-copy", (DISTINCT,), ()),
    ("even", (DISTINCT, DISTINCT), ()),
    ("locally repeated", ((0, 1, 1), (0, 1, 0)), ()),
    ("boundary", (DISTINCT, (0, 1, 1)), ((0, 1),)),
    ("transition", (DISTINCT, (0, 1, 1), (0, 1, 1)), ()),
    ("interior", (DISTINCT,) + ((0, 1, 1),) * 3, ()),
    ("interior with a fixed site", (DISTINCT,) + ((0, 1, 0),) * 4, ((2, 0),)),
)


def determinant(small):
    answer = ZERO
    for cols in permutations(range(3)):
        inversions = sum(cols[left] > cols[right] for left, right in combinations(range(3), 2))
        term = ONE
        for row, col in enumerate(cols):
            term = multiply(term, small.get((row, col), ZERO))
        answer = add(answer, times_real(term, (-1) ** inversions))
    return answer


def divide(value, divisor):
    conjugate = (divisor[0], -divisor[1])
    return times_real(multiply(value, conjugate), Fraction(1, norm(divisor)))


def with_kernel(centers, middle_edge, second, third):
    first_center, second_center, third_center = centers
    first_edge = divide(times_real(first_center, -1), second)
    last_edge = times_real(multiply(third_center, third), -1)
    reverse = times_real(add(multiply(second_center, second), multiply(middle_edge, third)), -1)
    return (*centers, first_edge, middle_edge, last_edge, reverse)


def samples():
    centers_and_middle = (
        real_amplitudes((1, 2, -1, 3)),
        ((2, 1), (-1, -1), (3, -2), (0, 2)),
        ((0, 2), (2, -3), (-2, 1), (Fraction(1, 3), Fraction(-2, 5))),
    )
    for *centers, middle_edge in centers_and_middle:
        for second, third in ((ONE, ZERO), (ONE, ONE), ((2, -1), (1, 2)), ((0, 1), (-2, 0))):
            yield with_kernel(centers, middle_edge, second, third)
    yield real_amplitudes((2, 0, 3, 0, 1, 2, -1))
    yield real_amplitudes((1, 3, 0, 0, -3, 2, 1))
    yield real_amplitudes((0, 2, 3, 1, -2, -3, 2))
    yield real_amplitudes((1, 1, 0, 0, 0, 0, 0))


def quartic(forward, product, deficit):
    return product**2 * deficit**4 - forward * product * deficit**3 + 1


def measures(aligned, fixed, amplitudes):
    words = tuple(zip(*aligned, strict=True))
    assert len(set(words)) == 3 and all(left != right for left, right in fixed)
    distances = tuple(sum(words[row][site] != words[col][site] for site in range(len(aligned)))
                      for row, col in EDGES[:3])
    weights = tuple(2**distance for distance in distances)
    small = dict(zip(POSITIONS, amplitudes, strict=True))
    assert determinant(small) == ZERO
    row_suffix = tuple(left for left, _ in fixed)
    col_suffix = tuple(right for _, right in fixed)
    matrix = {(words[row] + row_suffix, words[col] + col_suffix): value for (row, col), value in small.items()}
    value = tensor_expectation(matrix)
    energy = 2**len(fixed) * sum(weight * norm(small[pos]) for pos, weight in zip(EDGES, (*weights, weights[0]), strict=True))
    assert value >= 0
    if sum(distances) % 2 == 0:
        assert value >= energy
    elif weights[0]**2 <= 4 * weights[1] * weights[2]:
        assert weights[0] * value >= (weights[0] - 2) * energy
    elif energy > value:
        deficit = (energy - value) / energy
        product = weights[1] * weights[2]
        assert product * deficit**2 < 1 and quartic(weights[0], product, deficit) >= 0
    return distances, weights, value, energy


def interior_approximation(weights, signs):
    forward, middle, last = map(Decimal, weights)
    product = middle * last
    lower, upper = 2 / forward, 1 / product.sqrt()
    assert quartic(forward, product, lower) > 0 and quartic(forward, product, upper) < 0
    for _ in range(150):
        midpoint = (lower + upper) / 2
        if quartic(forward, product, midpoint) > 0:
            lower = midpoint
        else:
            upper = midpoint
    rho = (lower + upper) / 2
    scaled_product = product * rho**2
    scaled_forward = forward * rho
    scaled_last = last * rho
    second = 1 / scaled_product.sqrt()
    third = ((second**2 - scaled_product) / (scaled_forward * scaled_last)).sqrt()
    sign12, sign31 = signs

    def near(value):
        return Fraction(value).limit_denominator(10**9)

    centers = real_amplitudes((near(second), -sign12 * near(second), near(-sign31 * second * scaled_forward * scaled_product)))
    middle_edge = near(sign12 * scaled_forward * scaled_last * third)
    return with_kernel(centers, (middle_edge, 0), (near(second), 0), (near(third), 0))


def main():
    checks = 0
    for label, aligned, fixed in CODES:
        for amplitudes in samples():
            distances, weights, _, _ = measures(aligned, fixed, amplitudes)
            checks += 1
        forward, middle, last = weights
        sign12, sign31 = (-1)**distances[0], (-1)**distances[2]
        if sum(distances) % 2 == 0:
            witness = real_amplitudes((0, 0, 0, 1, 0, 0, 0))
            expected = Fraction(1)
        elif forward**2 <= 4 * middle * last:
            witness = real_amplitudes((1, -sign12, -2 * sign31, 1, 0, 0, -sign12))
            expected = 1 - Fraction(2, forward)
        else:
            with localcontext() as context:
                context.prec = 60
                witness = interior_approximation(weights, (sign12, sign31))
            expected = None
        _, _, value, energy = measures(aligned, fixed, witness)
        checks += 1
        assert energy > 0
        ratio = value / energy
        if expected is not None:
            assert ratio == expected
            if label == "one-copy":
                assert (value, energy) == (0, 4)
            print(f"Werner seven: {label}, distances={distances}, Q={value}, E={energy}, Q/E={ratio}")
        else:
            assert all(norm(entry) > 0 for entry in witness)
            upper_deficit = 1 - ratio + Fraction(1, 10**20)
            assert middle * last * upper_deficit**2 < 1 and quartic(forward, middle * last, upper_deficit) < 0
            print(f"Werner seven: {label}, distances={distances}, Q/E={float(ratio):.15f}, exact gap < 1e-20")
    print(f"Werner seven: {checks} exact partial-trace checks across {len(CODES)} codes")


if __name__ == "__main__":
    main()
