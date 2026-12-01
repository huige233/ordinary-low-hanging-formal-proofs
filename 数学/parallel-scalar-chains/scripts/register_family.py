"""Finite inductive invariant for n = 37*2**t + 3 at minimum depth."""

from functools import cache
from itertools import combinations, combinations_with_replacement


SCALE = 256
MODULUS = 64
HIGH = 37 * SCALE // 64
MIN_PARENT = 2 * HIGH - SCALE


def cell(value, depth):
    head, tail = divmod(value * SCALE, 2**depth)
    return head, bool(tail), value % MODULUS


@cache
def age(value):
    head, open_end, residue = value
    return head // 2, bool(head % 2 or open_end), residue


@cache
def outputs(left, right, signed):
    head, open_left, residue = left
    other, open_right, second = right
    choices = set()
    for sign in (1, -1) if signed else (1,):
        base = head + sign * other
        low = base - (sign < 0 and open_right)
        high = base + open_left + (sign > 0 and open_right)
        remainder = (residue + sign * second) % MODULUS
        for integer in range(max(0, low // 2), min(SCALE, high // 2) + 1):
            point = 2 * integer
            if low < point < high or low == high == point:
                choices.add((integer, False, remainder))
            if low < point + 2 and point < high or low == high == point + 1:
                choices.add((integer, True, remainder))
    return choices


def successors(live, unit, extra, registers, limit, signed):
    old = {age(value) for value in live}
    inputs = set(live) | {unit}
    possible = set()
    for left, right in combinations_with_replacement(inputs, 2):
        possible.update(outputs(left, right, signed))
        if signed:
            possible.update(outputs(right, left, signed))
    for high in possible:
        if high[0] + high[1] <= HIGH:
            continue
        for other in (None, *possible) if extra < limit else (None,):
            required = {high} if other is None else {high, other}
            if other is not None and (other == high or other in old):
                continue
            retain = old - required
            count = min(len(retain), registers - len(required))
            for carried in combinations(retain, count):
                yield tuple(sorted(required.union(carried))), extra + (other is not None)


def certify(registers, limit, signed=True):
    states = {(): 0}
    depth = 0
    stable_from = None
    while True:
        unit = cell(1, depth)
        following = {}
        for live, extra in states.items():
            for new, paid in successors(live, unit, extra, registers, limit, signed):
                if paid < following.get(new, limit + 1):
                    following[new] = paid
        depth += 1
        if depth == 9 and not signed:
            if any(cell(299, depth) in live for live in following):
                raise ValueError("abstract target 299 reached")
            return depth, len(following)
        if depth >= 10:
            target = cell(37 * 2**(depth - 6) + 3, depth)
            if any(target in live for live in following):
                raise ValueError(f"abstract target reached at depth {depth}")
        if depth >= 13 and following == states:
            stable_from = depth - 1
            break
        states = following
    return stable_from, len(states)


def above(value, cutoff):
    return value[0] + value[1] > cutoff


def unlimited_successors(live, spare, depth):
    old = frozenset(age(value) for value in live)
    large_old = frozenset(value for value in old if above(value, MIN_PARENT))
    sums = set()
    side = set()
    for left, right in combinations_with_replacement(live | {cell(1, depth)}, 2):
        sums.update(outputs(left, right, False))
        if spare:
            side.update(outputs(left, right, True))
            side.update(outputs(right, left, True))
    for high in sums:
        if not above(high, HIGH):
            continue
        yield spare, (old if spare else large_old) | {high}
        if spare:
            spent = large_old | {high}
            for second in side:
                yield False, spent | {second} if above(second, MIN_PARENT) else spent


def certify_unlimited():
    states = {(True, frozenset())}
    depth = 0
    while True:
        following = {entry for spare, live in states for entry in unlimited_successors(live, spare, depth)}
        depth += 1
        if depth >= 10:
            target = cell(37 * 2**(depth - 6) + 3, depth)
            if any(target in live for _, live in following):
                raise ValueError(f"unrestricted abstract target reached at depth {depth}")
        if depth >= 13 and following == states:
            return depth - 1, len(states)
        states = following


if __name__ == "__main__":
    for registers, extra in ((2, 2), (3, 1)):
        depth, size = certify(registers, extra, False)
        print(f"pure n=299: {registers} registers, {extra} spare gates excluded at depth {depth}")
        depth, size = certify(registers, extra)
        print(f"{registers} registers, {extra} spare gates: fixed point at {depth}, {size} states")
    depth, size = certify_unlimited()
    print(f"unrestricted registers and lanes, one spare gate: fixed point at {depth}, {size} states")
