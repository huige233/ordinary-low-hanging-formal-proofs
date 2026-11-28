"""Exact checks for open ±J strips with three faces per column. Python 3.10+."""

from collections import defaultdict
from fractions import Fraction
from math import gcd, lcm


MIRROR = (0, 4, 2, 6, 1, 5, 3, 7)
BULK = tuple(3 ** (state ^ (state << 1)).bit_count()
             * 4 ** (4 - (state ^ (state << 1)).bit_count()) for state in range(8))
SEAM = tuple(4 ** (3 - state.bit_count()) for state in range(8))


def exact_quotient(value, factor):
    quotient, remainder = divmod(value, factor)
    if remainder:
        raise ArithmeticError(f"nonintegral quotient with denominator {factor}")
    return quotient


def digit_word(code, width):
    return tuple((code >> (3 * index)) & 7 for index in range(width))


def word_code(word):
    return sum(digit << (3 * index) for index, digit in enumerate(word))


def orbit_representative(code, width):
    reverse = reflected = reverse_reflected = 0
    for index in range(width):
        digit = (code >> (3 * index)) & 7
        reverse = (reverse << 3) | digit
        reflected |= MIRROR[digit] << (3 * index)
        reverse_reflected = (reverse_reflected << 3) | MIRROR[digit]
    return min(code, reverse, reflected, reverse_reflected)


def walsh_census(width):
    if width == 3:
        raise ValueError("the square also admits transposition")
    values = []
    for chosen_faces in range(1 << (3 * width)):
        previous, weight = 0, 1
        for position in range(width):
            current = (chosen_faces >> (3 * position)) & 7
            weight *= SEAM[current ^ previous] * BULK[current]
            previous = current
        values.append(weight * SEAM[previous])
    for index in range(3 * width):
        step = 1 << index
        for start in range(0, len(values), 2 * step):
            for left in range(start, start + step):
                right = left + step
                values[left], values[right] = values[left] + values[right], values[left] - values[right]
    signatures = defaultdict(list)
    for code, value in enumerate(values):
        if orbit_representative(code, width) == code:
            signatures[value].append(code)
    collisions = sorted(tuple(bucket) for bucket in signatures.values() if len(bucket) > 1)
    return sum(map(len, signatures.values())), len(signatures), collisions


def vertical_defects(spins, signs):
    return (((spins ^ (spins >> 1)) & 7) ^ signs).bit_count()


def spin_histogram(word):
    """Pack the joint integer histogram of unsatisfied horizontal/vertical bonds."""
    width = len(word)
    bin_bits = 4 * (width + 1) + 1
    stride = 3 * (width + 1) + 1
    signs = 0
    field = [1 << (bin_bits * vertical_defects(spins, signs)) for spins in range(16)]
    for frustration in word:
        signs ^= frustration
        field = [sum(previous_value << (bin_bits * (stride * (previous ^ spins).bit_count()))
                     for previous, previous_value in enumerate(field))
                 << (bin_bits * vertical_defects(spins, signs)) for spins in range(16)]
    return sum(field)


def coefficient_22(word):
    width = len(word)
    horizontal, vertical = 4 * width, 3 * (width + 1)
    bin_bits = 4 * (width + 1) + 1
    mask = (1 << bin_bits) - 1
    histogram = spin_histogram(word)
    total = 0
    for broken_horizontal in range(horizontal + 1):
        h_pair = ((horizontal - 2 * broken_horizontal) ** 2 - horizontal) // 2
        for broken_vertical in range(vertical + 1):
            v_pair = ((vertical - 2 * broken_vertical) ** 2 - vertical) // 2
            total += (histogram & mask) * h_pair * v_pair
            histogram >>= bin_bits
    assert histogram == 0
    return exact_quotient(total, 1 << (4 * (width + 1)))


def physical_value(word):
    """Direct trace over spin columns at tanh(K_h)=3/4, tanh(K_v)=1/4."""
    horizontal_weights = tuple(7 ** (4 - broken) for broken in range(5))
    vertical_weights = tuple(5 ** (3 - broken) * 3 ** broken for broken in range(4))
    signs = 0
    field = [vertical_weights[vertical_defects(spins, signs)] for spins in range(16)]
    for frustration in word:
        signs ^= frustration
        field = [vertical_weights[vertical_defects(spins, signs)] *
                 sum(weight * horizontal_weights[(previous ^ spins).bit_count()]
                     for previous, weight in enumerate(field)) for spins in range(16)]
    return exact_quotient(sum(field), 1 << (4 * (len(word) + 1)))


def character(frustration, selection):
    return -1 if (frustration & selection).bit_count() % 2 else 1


def primitive(values):
    content = gcd(*values)
    if content == 0:
        raise ValueError("zero boundary profile")
    return [value // content for value in values]


def recover(ratios):
    denominator = lcm(*(ratio.denominator for ratio in ratios))
    integers = [ratio.numerator * (denominator // ratio.denominator) for ratio in ratios]
    weights = [seam * bulk for seam, bulk in zip(SEAM, BULK)]
    common_weight = lcm(*weights)
    field = primitive([sum(character(probe, state) * value for probe, value in enumerate(integers))
                       * (common_weight // weights[state]) for state in range(8)])
    common_bulk = lcm(*BULK)
    recovered = []
    while True:
        unconnected = [sum((-1) ** (state ^ source).bit_count() * SEAM[state ^ source] * value
                           for source, value in enumerate(field)) for state in range(8)]
        if all(value == 0 for value in unconnected[1:]):
            assert unconnected[0] != 0
            return tuple(reversed(recovered))
        signed = primitive([value * (common_bulk // bulk) for value, bulk in zip(unconnected, BULK)])
        reference = signed[0] % 3
        assert reference and all(value % 3 for value in signed)
        latest = sum(state for state in (1, 2, 4) if signed[state] % 3 != reference)
        recovered.append(latest)
        field = [character(latest, state) * value for state, value in enumerate(signed)]
        assert all(value % 3 == reference for value in field)


def main():
    expected_counts = {4: (1120, 1120), 5: (8640, 8627), 6: (66816, 66816)}
    cores = ((6, 3, 1), (6, 6, 1))
    for width, counts in expected_counts.items():
        orbits, values, collisions = walsh_census(width)
        assert (orbits, values) == counts
        assert all(len(bucket) == 2 for bucket in collisions)
        for first, second in collisions:
            left, right = digit_word(first, width), digit_word(second, width)
            assert spin_histogram(left) == spin_histogram(right)
        print(f"width {width}: {orbits} rectangle orbits, {values} bivariate signatures, "
              f"{len(collisions)} double fibers")
        if collisions:
            print("  width-5 pairs (base-8 digits, first column least significant):", collisions)
            padded = {tuple(sorted(orbit_representative(word_code((digit,) + core + (MIRROR[digit],)), 5)
                                   for core in cores)) for digit in range(8)}
            assert len(padded) == 8 and padded.issubset(collisions)
            print("  one-column mirror padding produces exactly 8 of these 13 pairs")

    for word in cores:
        baseline = coefficient_22(word)
        for index, column in enumerate(word):
            signs = tuple(character(column, state) for state in (1, 2, 4))
            for flip, expected in zip((1, 3, 4), (2 * signs[0], 2 * (signs[0] + signs[1]), 2 * signs[2])):
                changed = word[:index] + (column ^ flip,) + word[index + 1:]
                assert baseline - coefficient_22(changed) == expected
    print("marked-edge fourth-order responses: 18/18 exact spin-spectrum checks")

    padding = (4, 7, 2, 5, 0, 1, 3)
    family = tuple(padding + core + tuple(MIRROR[digit] for digit in reversed(padding)) for core in cores)
    assert physical_value(family[0]) == physical_value(family[1])
    for word in ((), *cores, *family, tuple((index * index + 3 * index + 1) % 8 for index in range(32))):
        readings = tuple(physical_value(word + (probe,)) for probe in range(8))
        ratios = [Fraction(value, readings[0]) for value in readings]
        assert recover(ratios) == word
    print("decoding eight spin traces from seven ratios, with width hidden: 0, 3, 17 and 32")

    left, right = (digit_word(code, 5) for code in (752, 944))
    differences = [physical_value(left + (probe,)) - physical_value(right + (probe,)) for probe in range(8)]
    assert any(differences)
    print("width-5 witness 752/944, scaled right-probe differences:", differences)


if __name__ == "__main__":
    main()
