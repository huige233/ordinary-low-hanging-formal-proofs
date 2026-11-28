"""Find a cyclic Steiner triple system with the three-point deletion property."""

from itertools import combinations
from functools import lru_cache
import argparse


def translates(block, order):
    return {tuple(sorted((item + shift) % order for item in block))
            for shift in range(order)}


def cyclic_designs(order):
    special = (0, order // 3, 2 * order // 3)
    needed = set(range(1, order // 2 + 1)) - {order // 3}
    choices = []
    for left, right in combinations(range(1, order), 2):
        block = (0, left, right)
        if block != min(translates(block, order)):
            continue
        gaps = {min(delta, order - delta) for delta in (left, right, right - left)}
        if len(gaps) == 3 and gaps <= needed:
            choices.append((gaps, block))

    def combine(uncovered, chosen):
        if not uncovered:
            yield [special] + chosen
            return
        least = min(uncovered)
        for gaps, block in choices:
            if least in gaps and gaps <= uncovered:
                yield from combine(uncovered - gaps, chosen + [block])

    yield from combine(needed, [])


def deletion_certificates(order, bases):
    blocks = sorted(set().union(*(translates(block, order) for block in bases)))
    pairs = [pair for block in blocks for pair in combinations(block, 2)]
    assert len(pairs) == len(set(pairs)) == order * (order - 1) // 2
    masks = [sum(1 << item for item in block) for block in blocks]
    through = [[index for index, block in enumerate(blocks) if point in block]
               for point in range(order)]

    @lru_cache(maxsize=None)
    def exact_cover(uncovered):
        if not uncovered:
            return ()
        best = None
        for point in range(order):
            if (uncovered >> point) & 1:
                available = [index for index in through[point]
                             if masks[index] & uncovered == masks[index]]
                if not available:
                    return None
                if best is None or len(available) < len(best):
                    best = available
        for index in best:
            tail = exact_cover(uncovered ^ masks[index])
            if tail is not None:
                return (index,) + tail
        return None

    certificates = {}
    for left, right in combinations(range(1, order), 2):
        missing = (0, left, right)
        if min(translates(missing, order)) != missing:
            continue
        remainder = ((1 << order) - 1) ^ sum(1 << point for point in missing)
        certificate = exact_cover(remainder)
        if certificate is None:
            return None
        flat = sorted(point for index in certificate for point in blocks[index])
        assert flat == sorted(set(range(order)) - set(missing))
        certificates[missing] = [blocks[index] for index in certificate]
    return blocks, certificates


def rooted_tables(order, bases, certificates):
    block_codes = {}
    for kind, base in enumerate(bases):
        for shift in range(order):
            block = tuple(sorted((point + shift) % order for point in base))
            block_codes.setdefault(block, kind * order + shift)
    incidents = [next(code for block, code in block_codes.items() if 0 in block and point in block)
                 for point in range(order)]
    rows = {}
    for missing, certificate in certificates.items():
        for shift in range(order):
            translated = tuple(sorted((point + shift) % order for point in missing))
            if translated[0] != 0 or translated in rows:
                continue
            blocks = [tuple(sorted((point + shift) % order for point in block))
                      for block in certificate]
            assert sorted(point for block in blocks for point in block) == sorted(set(range(order)) - set(translated))
            rows[translated] = sum(block_codes[block] << (8 * index) for index, block in enumerate(blocks))
    packed = [rows[0, left, right] for right in range(2, order) for left in range(1, right)]
    return incidents, packed


def check_every_deletion(order, bases, blocks, packed):
    universe = set(range(order))
    catalogue = set(blocks)
    checked = 0
    for first, second, third in combinations(range(order), 3):
        left, right = second - first, third - first
        index = (right - 1) * (right - 2) // 2 + left - 1
        word = packed[index]
        remainder = universe - {first, second, third}
        for _ in range((order - 3) // 3):
            word, code = divmod(word, 256)
            shape, origin = divmod(code, order)
            block = tuple(sorted((first + origin + point) % order for point in bases[shape]))
            if block not in catalogue or not set(block) <= remainder:
                raise ValueError(f'invalid certificate for deletion {(first, second, third)}')
            remainder.difference_update(block)
        if remainder or word:
            raise ValueError(f'incomplete certificate for deletion {(first, second, third)}')
        checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--order', type=int, default=27)
    parser.add_argument('--lean-data', action='store_true', help='emit the two compact Lean certificate tables')
    args = parser.parse_args()
    if args.order < 9 or args.order % 6 != 3:
        parser.error('the order must be 3 modulo 6 and at least 9')
    for serial, bases in enumerate(cyclic_designs(args.order), start=1):
        result = deletion_certificates(args.order, bases)
        if result is not None:
            blocks, certificates = result
            incidents, packed = rooted_tables(args.order, bases, certificates)
            checked = check_every_deletion(args.order, bases, blocks, packed)
            if args.lean_data:
                if args.order != 27:
                    parser.error('the Lean tables are encoded for order 27')
                print('namespace Steiner27.Data\n')
                for name, values in [('throughCodes', incidents), ('packedRows', packed)]:
                    print(f'def {name} : Array Nat := #[')
                    print(',\n'.join('  ' + ', '.join(hex(value) for value in values[index:index + 5])
                                      for index in range(0, len(values), 5)) + ']')
                print('\nend Steiner27.Data')
            else:
                print(f'Order {args.order}, cyclic design {serial}, base blocks {bases}')
                print(f'{len(blocks)} blocks; {len(certificates)} translation orbits of all three-point deletions covered')
                print(f'{len(packed)} rooted certificates, {(args.order - 3) // 3} blocks in each')
                print(f'{checked} unordered three-point deletions rechecked directly')
            return
    raise SystemExit('No cyclic design with the required property was found')


if __name__ == '__main__':
    main()
