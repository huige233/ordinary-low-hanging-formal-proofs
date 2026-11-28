import argparse
from functools import cache
from itertools import product

import sympy as sym


total, ends, imbalance, split = sym.symbols('N H D U')
leaves = [(ends + split) / 2, (total - ends + split - imbalance) / 2,
          (total - ends - split + imbalance) / 2, (ends - split) / 2]
cutoff = 5


@cache
def factor(index, color, degree):
    return sum(sym.prod(leaves[index] - j for j in range(sum(parts))) /
               sym.prod(sym.factorial(p) for p in parts)
               for parts in product(range(degree + 1), repeat=2)
               if sum(p * c for p, c in zip(parts, sorted({1, 2, 3} - {color}))) == degree)


def initial_coefficient(exponent):
    terms = []
    for colors in product((1, 2, 3), repeat=4):
        if any(left == right for left, right in zip(colors, colors[1:])):
            continue
        degree = exponent - sum(colors)
        if degree < 0:
            continue
        for first in range(degree + 1):
            for second in range(degree - first + 1):
                for third in range(degree - first - second + 1):
                    parts = first, second, third, degree - first - second - third
                    terms.append(sym.prod(factor(index, c, d)
                                          for index, (c, d) in enumerate(zip(colors, parts))))
    return sym.factor(sum(terms))


def invariants(parameters):
    first, second, third, last = parameters
    return {total: sum(parameters), ends: first + last,
            imbalance: first - second + third - last, split: first - last}


def distance_sum(parameters):
    ratio = -sym.Rational(1, 3)
    within = sum(size * (size - 1) / sym.Integer(2) for size in parameters)
    between = sum(ratio ** (right - left) * (1 + ratio * parameters[left]) *
                  (1 + ratio * parameters[right]) for left in range(4)
                  for right in range(left + 1, 4))
    return ratio * sum(parameters) + ratio ** 2 * within + between


def third_zero_correction(exponent, parameters):
    first, second, third, last = parameters
    assert third == 4 and exponent in (9, 10)

    def leaf_jet(color, size):
        linear = 0 if color == 1 else size
        quadratic = {1: size, 2: size * (size - 1) / sym.Integer(2),
                     3: size * (size + 1) / sym.Integer(2)}[color]
        return 1, linear, quadratic

    terms = []
    for left, middle, right in product((1, 2, 3), repeat=3):
        degree = exponent - 4 - left - middle - right
        if left == middle or degree < 0:
            continue
        jets = [(1, 4, 10), leaf_jet(left, first), leaf_jet(middle, second),
                leaf_jet(right, last)]
        for parts in product(range(degree + 1), repeat=4):
            if sum(parts) == degree:
                terms.append(sym.prod(jet[part] for jet, part in zip(jets, parts)))
    return sym.expand(sum(terms))


def evaluate_mod(parameters, argument, modulus):
    leaf_factors = [sum(argument ** other for other in range(4) if other != color)
                    for color in range(4)]
    result = 0
    for colors in product(range(4), repeat=4):
        if all(left != right for left, right in zip(colors, colors[1:])):
            result += pow(argument, sum(colors), modulus) * sym.prod(
                pow(leaf_factors[color], size, modulus) for color, size in zip(colors, parameters))
    return result % modulus


def check_boundary():
    x, y, w, t, j = sym.symbols('x y w t j')
    first = (x, y, t + 5, w + t)
    second = (x + t + 1, y + t, 4, w)

    def equal(actual, expected):
        residual = sym.cancel(actual - expected)
        assert residual == 0, residual

    variance = (2 * t + 3) * x + 3 * t * y - 12 * t - 15 - (2 * t - 1) * w
    equal(486 * (distance_sum(second) - distance_sum(first)), 16 * variance)
    equal(486 * (distance_sum((x + 1, 4, 4, w + 1)) - distance_sum((x, 5, 5, w))),
          16 * (4 * (x + w) - 29))
    equal(486 * (distance_sum((x + 1, y, 4, w)) - distance_sum((x, y, 5, w))),
          16 * (3 * x + w - 15))

    def positive_difference(exponent, source, target):
        expression = initial_coefficient(exponent)
        return sym.expand(expression.xreplace(invariants(target)) - expression.xreplace(invariants(source)))

    ninth = third_zero_correction(9, second)
    equal(ninth, 2 * t + x + y + 13)
    equal(positive_difference(9, first, second) + ninth, x - y + 7)
    tenth = third_zero_correction(10, second)
    equal(2 * tenth, 2 * t ** 2 + 2 * t * x + 2 * t * y + 28 * t +
          8 * w + x ** 2 + 15 * x + y ** 2 + 13 * y + 98)
    residual = (positive_difference(10, first, second) + tenth).subs(y, x + 7)
    equal(residual, -t * w + 3 * t * x + 5 * t + 3 * w + x + 12)
    w_from_variance = sym.solve(variance.subs(y, x + 7), w)[0]
    equal((2 * t - 1) * residual.subs(w, w_from_variance),
          t ** 2 * x + t ** 2 + 11 * t * x + 61 * t + 8 * x - 57)
    equal(positive_difference(11, (9, j, j + 3, 7), (10, j + 1, j + 2, 6)), 2 * j - 38)
    print('Verified symbolic variance differences and positive/zero-spine coefficients at degrees 9, 10, 11.')

    for source, target, expected in [
        ((10, 11, 12, 6), (9, 10, 13, 7), (5, 9)),
        ((5, 11, 6, 32), (7, 12, 4, 31), (4, 10)),
        ((5, 11, 21, 32), (22, 27, 4, 16), (4, 10)),
    ]:
        residues = (evaluate_mod(source, 2, 11), evaluate_mod(target, 2, 11))
        assert residues == expected, (source, target, residues)
        print(f'P(2) modulo 11 on {source} and {target}: {residues}')

    differences = [(evaluate_mod((10, j+1, j+2, 6), 7, 11) -
                    evaluate_mod((9, j, j+3, 7), 7, 11)) % 11 for j in range(10)]
    assert differences == [1, 6, 3, 3, 4, 4, 2, 3, 1, 6]
    print(f'Exceptional family, P_a(7)-P_b(7) modulo 11 for j = 0,...,9: {differences}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--boundary', action='store_true', help='check the four-leaf boundary identities')
    if parser.parse_args().boundary:
        check_boundary()
    else:
        for exponent in range(6, 6 + cutoff + 1):
            print(exponent, sym.collect(sym.expand(initial_coefficient(exponent)), split), flush=True)
