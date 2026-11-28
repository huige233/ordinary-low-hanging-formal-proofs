"""Exact finite checks for the anchored binary Schrödinger chains."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


LEFT = "011001101001"
RIGHT = "011010011001"


def propagate(word, alpha, beta, current=1, previous=0):
    for letter in reversed(word):
        coefficient = alpha if letter == "0" else beta
        current, previous = coefficient * current - previous, current
    return current, previous


def trace(word, alpha, beta):
    return propagate(word, alpha, beta)[0] + propagate(word, alpha, beta, 0, 1)[1]


def bracelet(word):
    if not word:
        return word
    return min(
        oriented[offset:] + oriented[:offset]
        for oriented in (word, word[::-1])
        for offset in range(len(word))
    )


def check_bracelets():
    total = 0
    final_classes = 0
    for size in range(13):
        groups = defaultdict(set)
        for letters in product("01", repeat=size):
            word = "".join(letters)
            groups[trace(word, 3, 4)].add(bracelet(word))
            total += 1
        collisions = [members for members in groups.values() if len(members) > 1]
        if size == 12:
            expected = {bracelet(LEFT), bracelet(RIGHT)}
            assert len(expected) == 2 and collisions == [expected]
            final_classes = sum(map(len, groups.values()))
        else:
            assert not collisions, (size, collisions)
    print(f"field | probe (3,4), lengths 0..12: {total} words; "
          f"{final_classes} length-12 bracelets, one ambiguous pair")


def cyclic_determinant(word, potentials, energy, twist):
    size = len(word)
    matrix = [[0] * size for _ in word]
    for site, letter in enumerate(word):
        matrix[site][site] = energy - potentials[int(letter)]
        neighbor = (site + 1) % size
        hopping = -twist if neighbor == 0 else -1
        matrix[neighbor][site] = matrix[site][neighbor] = hopping
    denominator = sign = 1
    for column in range(size - 1):
        if not matrix[column][column]:
            pivot = next((row for row in range(column + 1, size) if matrix[row][column]), None)
            if pivot is None:
                return 0
            matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
            sign *= -1
        diagonal = matrix[column][column]
        for row in range(column + 1, size):
            for entry in range(column + 1, size):
                numerator = diagonal * matrix[row][entry] - matrix[row][column] * matrix[column][entry]
                quotient, remainder = divmod(numerator, denominator)
                assert remainder == 0
                matrix[row][entry] = quotient
        denominator = diagonal
    return sign * matrix[-1][-1]


def check_boundary():
    spectra = 0
    for potentials in ((0, 1), (-2, 3), (4, -1)):
        for energy in range(-6, 7):
            alpha, beta = (energy - value for value in potentials)
            floquet_trace = trace(LEFT, alpha, beta)
            assert floquet_trace == trace(RIGHT, alpha, beta)
            for twist in (-1, 1):
                for word in (LEFT, RIGHT):
                    assert cyclic_determinant(word, potentials, energy, twist) == floquet_trace - 2 * twist
                    spectra += 1
    print(f"field | {spectra} closed-chain Hamiltonian determinants, periodic and antiperiodic")

    counts = 0
    for half_contrast in map(Fraction, ("-2", "-3/2", "-1", "0", "1/2", "1", "3/2", "2")):
        contrast_square = half_contrast ** 2
        for numerator in range(-10, 11):
            midpoint = Fraction(numerator, 4)
            alpha, beta = midpoint + half_contrast, midpoint - half_contrast
            first = propagate(LEFT, alpha, beta)
            second = propagate(RIGHT, alpha, beta)
            delta = tuple(left - right for left, right in zip(first, second))
            assert delta == (-(alpha - beta) * (alpha + beta), -(alpha - beta) * alpha * beta)
            gap = sum(component ** 2 for component in delta)
            small = contrast_square <= 2
            sharp = (2 * half_contrast) ** 2 * (contrast_square ** 2 if small else 4 * contrast_square - 4)
            assert gap >= sharp
            extremizer = midpoint == 0 if small else midpoint ** 2 == contrast_square - 2
            assert (gap == sharp) == (half_contrast == 0 or extremizer)
            assert (gap == 0) == (half_contrast == 0)
            counts += 1
    print(f"field | {counts} exact open-chain responses; sharp gaps 4 at (t,h)=(0,1) "
          "and 45 at (t,h)=(+/-1/2,3/2)")


def main():
    check_bracelets()
    check_boundary()


if __name__ == "__main__":
    main()
