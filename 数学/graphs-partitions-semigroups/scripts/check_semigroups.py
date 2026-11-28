from heapq import heappop, heappush
from math import gcd


def apery_from_generators(generators):
    base = generators[0]
    distances = [None] * base
    distances[0] = 0
    queue = [(0, 0)]
    while queue:
        distance, residue = heappop(queue)
        if distances[residue] != distance:
            continue
        for generator in generators[1:]:
            shifted = distance + generator
            next_residue = shifted % base
            previous = distances[next_residue]
            if previous is None or shifted < previous:
                distances[next_residue] = shifted
                heappush(queue, (shifted, next_residue))
    assert None not in distances, generators
    return distances


def pf_from_apery(generators, apery):
    base = generators[0]

    def is_member(number):
        return number >= apery[number % base]

    gaps = (minimum - base for minimum in apery)
    return {gap for gap in gaps if all(is_member(gap + gen) for gen in generators)}


def thresholds(last_row, stride, last_width):
    apery = min(stride - last_width, max(0, stride - last_row - 2))
    frontier = min(stride - last_width, stride - last_row - 1)
    return apery, frontier


def check_case(last_row, stride, last_width, dilation):
    base = last_row * stride + last_width
    generators = tuple(base + dilation * offset for offset in (0, 1, stride, stride + 1))
    expected_apery = [None] * base
    expected_pf = set()
    for coordinate in range(base):
        row, col = divmod(coordinate, stride)
        minimum = max(row, col) * base + dilation * coordinate
        expected_apery[dilation * coordinate % base] = minimum
        on_last_column = row < last_row and col == stride - 1
        end_of_last_row = row == last_row and col == last_width - 1
        start_of_last_row = row == last_row and col < min(last_width - 1, last_row)
        above_cut = row == last_row - 1 and last_width <= col < last_row - 1
        if on_last_column or end_of_last_row or start_of_last_row or above_cut:
            expected_pf.add(minimum - base)
    apery = apery_from_generators(generators)
    pseudo = pf_from_apery(generators, apery)
    expected_type = 2 * last_row + (last_width > last_row) - (last_width < last_row)
    apery_threshold, pf_threshold = thresholds(last_row, stride, last_width)
    case = (last_row, stride, last_width, dilation)
    assert (apery == expected_apery) == (dilation >= apery_threshold), (case, 'Apery table')
    assert (pseudo == expected_pf) == (dilation >= pf_threshold), (case, 'PF table')
    if dilation >= pf_threshold:
        assert len(pseudo) == expected_type, (case, 'type', len(pseudo), expected_type)
    frobenius = max(apery) - base
    assert max(pseudo) == frobenius, (case, 'largest gap')
    if last_width == stride and dilation == 1:
        rows = last_row + 1
        rectangular_pf = {(stride - 2) * base + row * stride + stride - 1 for row in range(rows)}
        rectangular_pf.update((rows - 2) * base + last_row * stride + col for col in range(last_row))
        assert pseudo == rectangular_pf, (case, 'rectangular PF')
        assert frobenius == (stride - 1) * base - 1, (case, 'rectangular Frobenius')
    return generators, sorted(pseudo), frobenius


def main():
    rectangular = 0
    conservative_counts = [0, 0, 0]
    conservative_residues = 0
    sharp_cases = 0
    sharp_residues = 0
    apery_comparisons = [0, 0, 0]
    pf_comparisons = [0, 0, 0]
    valid_tables = [0, 0, 0]
    for stride in range(2, 33):
        for last_row in range(1, stride):
            for last_width in range(1, stride + 1):
                base = last_row * stride + last_width
                rectangular_shape = last_width == stride
                general_shape = last_row >= 2 and stride <= 19
                if not general_shape and not rectangular_shape:
                    continue
                max_dilation = max(stride + 1, stride - last_width + 6) if general_shape else 1
                for dilation in range(1, max_dilation + 1):
                    rectangle = rectangular_shape and dilation == 1
                    sharp = general_shape and dilation <= stride + 1
                    conservative = general_shape and stride <= 18 and 1 <= dilation - stride + last_width <= 6
                    if not (rectangle or sharp or conservative) or gcd(base, dilation) != 1:
                        continue
                    check_case(last_row, stride, last_width, dilation)
                    rectangular += rectangle
                    if conservative:
                        region = (last_width > last_row) - (last_width < last_row)
                        conservative_counts[region + 1] += 1
                        conservative_residues += base
                    if sharp:
                        sharp_cases += 1
                        sharp_residues += base
                        apery, frontier = thresholds(last_row, stride, last_width)
                        apery_comparisons[1 + (dilation > apery) - (dilation < apery)] += 1
                        pf_comparisons[1 + (dilation > frontier) - (dilation < frontier)] += 1
                        valid_tables[(dilation >= apery) + (dilation >= frontier)] += 1
    print(f'Rectangles, 2 <= m <= h <= 32: {rectangular} cases')
    print(f'Conservative range: {sum(conservative_counts)} cases; Apery entries: {conservative_residues}')
    print('Cases by c<M, c=M, c>M:', conservative_counts)
    print(f'Sharp range: {sharp_cases} cases; Apery entries: {sharp_residues}')
    print('Dilation below, at, and above the Apery threshold:', apery_comparisons)
    print('Dilation below, at, and above the PF threshold:', pf_comparisons)
    print('Neither table, only Apery table, both tables:', valid_tables)
    print('Rectangle m=3, h=5:', check_case(2, 5, 5, 1))
    for last_width in (2, 3, 4):
        print(f'M=3, h=5, c={last_width}, d=5:', check_case(3, 5, last_width, 5))
    for dilation in (3, 4, 5):
        print(f'M=2, h=8, c=1, d={dilation}:', check_case(2, 8, 1, dilation))


if __name__ == '__main__':
    main()
