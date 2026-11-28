"""Exact spin-energy enumeration on open rectangles, with Python's standard library."""

from collections import defaultdict
from itertools import combinations
from math import comb


def representatives(width, height):
    result = []
    for mask in range(1 << (width * height)):
        rows = [tuple((mask >> (y * width + x)) & 1 for x in range(width))
                for y in range(height)]
        orbit = set()
        for axes in [rows, list(zip(*rows))] if width == height else [rows]:
            for ordered in (axes, axes[::-1]):
                for step in (1, -1):
                    bits = [bit for row in ordered for bit in row[::step]]
                    orbit.add(sum(bit << index for index, bit in enumerate(bits)))
        if mask == min(orbit):
            result.append(mask)
    return result


def negative_vertical_bonds(width, height, mask):
    """Fix horizontal bonds and the left column vertical bonds to be positive."""
    result = 0
    for y in range(height):
        sign = 0
        for x in range(width):
            sign ^= (mask >> (y * width + x)) & 1
            result |= sign << (y * (width + 1) + x + 1)
    return result


def enumerate_spins(width, height):
    stride = width + 1
    horizontal = sum(1 << (y * stride + x) for x in range(width) for y in range(height + 1))
    vertical = (1 << (height * stride)) - 1
    spin_count = 1 << ((height + 1) * stride)
    walls = [((spins ^ (spins >> 1)) & horizontal, (spins ^ (spins >> stride)) & vertical)
             for spins in range(spin_count)]
    return walls, horizontal, vertical


def joint_spectrum(horizontal_counts, negative_vertical, horizontal_edges, vertical_edges):
    stride = vertical_edges + 1
    density = [0] * ((horizontal_edges + 1) * stride)
    for horizontal_count, vertical in horizontal_counts:
        unsatisfied_vertical = (vertical ^ negative_vertical).bit_count()
        density[horizontal_count * stride + unsatisfied_vertical] += 1
    return tuple(density)


def collisions(profiles):
    fibers = defaultdict(list)
    for mask, profile in profiles.items():
        fibers[profile].append(mask)
    return sorted(pair for masks in fibers.values() for pair in combinations(masks, 2))


def response_from_bond_flips(walls, horizontal, vertical, negative_vertical):
    """Recover the degree-six coefficient from raw spin energies before and after a bond flip."""
    edges = horizontal.bit_count() + vertical.bit_count()
    order = 6
    coefficient = [sum((-1) ** index * comb(broken, index) * comb(edges - broken, order - index)
                       for index in range(order + 1)) for broken in range(edges + 1)]
    states = [(broken_h, wall_v ^ negative_vertical) for broken_h, wall_v in walls]
    weighted = [(broken_h, broken_v, broken_h.bit_count() + broken_v.bit_count())
                for broken_h, broken_v in states]
    baseline = sum(coefficient[count] for _, _, count in weighted)
    power = 0
    for direction, bonds in enumerate((horizontal, vertical)):
        for index in range(bonds.bit_length()):
            edge = 1 << index
            if bonds & edge:
                flipped = sum(coefficient[count - 1 if (broken_h, broken_v)[direction] & edge else count + 1]
                              for broken_h, broken_v, count in weighted)
                marked, remainder = divmod(baseline - flipped, 2 * len(states))
                assert remainder == 0
                power += marked ** 2
    return power


def main():
    for width, height, expected_reps, expected_pairs in (
        (2, 2, 6, []), (3, 2, 24, []), (4, 2, 76, []), (3, 3, 102, [(94, 118)])
    ):
        walls, horizontal, vertical = enumerate_spins(width, height)
        horizontal_counts = [(broken_h.bit_count(), broken_v) for broken_h, broken_v in walls]
        horizontal_edges, vertical_edges = horizontal.bit_count(), vertical.bit_count()
        masks = representatives(width, height)
        assert len(masks) == expected_reps
        profiles = {}
        isotropic = {}
        direct = {}
        for mask in masks:
            negative = negative_vertical_bonds(width, height, mask)
            density = joint_spectrum(horizontal_counts, negative, horizontal_edges, vertical_edges)
            assert sum(density) == len(walls)
            direct[mask] = density
            if width == height:
                stride = vertical_edges + 1
                swapped = tuple(density[col * stride + row] for row in range(stride) for col in range(stride))
                profiles[mask] = min(density, swapped)
            else:
                profiles[mask] = density
            if (width, height) in ((2, 2), (3, 2)):
                counts = [0] * (horizontal_edges + vertical_edges + 1)
                for index, multiplicity in enumerate(density):
                    broken_h, broken_v = divmod(index, vertical_edges + 1)
                    counts[broken_h + broken_v] += multiplicity
                isotropic[mask] = tuple(counts)
        pairs = collisions(profiles)
        assert pairs == expected_pairs, pairs
        print(f"Ising {width}x{height} faces: {len(masks)} orbits, {len(walls)} spin states/orbit, "
              f"bivariate collisions {pairs}")
        if isotropic:
            pairs = collisions(isotropic)
            assert pairs == ([(30, 45)] if width == 3 else []), pairs
            print(f"  isotropic collisions {pairs}")
        if (width, height) == (3, 3):
            assert direct[94] == direct[118]
            powers = [response_from_bond_flips(walls, horizontal, vertical,
                      negative_vertical_bonds(width, height, mask)) for mask in (94, 118)]
            assert powers == [32, 64], powers
            print(f"  oriented joint spectra agree for 94 and 118; bond-flip powers {powers}")


if __name__ == "__main__":
    main()
