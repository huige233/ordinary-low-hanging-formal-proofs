from fractions import Fraction
from math import gcd


def check(slope, start):
    numerator, denominator = slope.numerator, slope.denominator
    for multiplier in range(start, start + 2 * denominator):
        k = denominator * multiplier
        n = numerator * multiplier - 1
        target, remainder = divmod(n * (n + 1), 2 * k)
        if remainder == 0 and k >= 1000:
            break
    else:
        raise ValueError((slope, start))
    pairs = (2 * n + 1 - target - 4) // 2
    triples = 6
    sevens = n - 6 * k + 4 * pairs + 3 * triples
    sixes = k - pairs - triples - sevens
    assert min(pairs, sixes, sevens) > 0
    sizes = [2] * pairs + [3] * triples + [6] * sixes + [7] * sevens
    assert sizes == sorted(sizes) and len(sizes) == k and sum(sizes) == n
    assert slope * k == n + 1
    used = 0
    awarded = 0
    slacks = []
    for j, size in enumerate(sizes, 1):
        awarded += sum(range(n - used - size + 1, n - used + 1))
        used += size
        slacks.append(awarded - j * target)
    assert min(slacks) == 0 and slacks[-1] == 0
    cutoff = target - n
    available = sum(x >= cutoff for x in range(1, n + 1))
    assert (cutoff - 1) + n < target and 3 * (cutoff - 1) < target
    required = 2 * pairs + triples
    assert available < required
    return (n, k, target, pairs, triples, sixes, sevens, min(slacks[:-1]), required, available)


if __name__ == '__main__':
    for slope in [Fraction(29, 10), Fraction(35, 12), Fraction(47, 16), Fraction(74, 25), Fraction(3)]:
        print(f'{slope}  n,k,S,e,f,r,v,min_proper_slack,demand,available = '
              f'{check(slope, (1000 + slope.denominator - 1) // slope.denominator)}')
    slopes = {Fraction(numerator, denominator) for denominator in range(1, 26)
              for numerator in range((29 * denominator + 9) // 10, 3 * denominator + 1)
              if gcd(numerator, denominator) == 1}
    for slope in slopes:
        for offset in (0, 50):
            check(slope, (1000 + slope.denominator - 1) // slope.denominator + offset)
    print(f'{len(slopes)} reduced slopes with denominator <= 25, two instances per slope: passed')
