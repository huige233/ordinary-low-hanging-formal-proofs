"""Construct or independently verify the four-letter prefix certificate."""

import argparse
import hashlib
from pathlib import Path


def search_witness(word):
    max_piece = max_repeat = len(word)
    for end in range(len(word), 5, -1):
        for earlier in range(end - 6, -1, -1):
            if word[earlier] != word[end - 1]:
                continue
            for size in range(1, min(earlier + 1, max_repeat, end - earlier - 5) + 1):
                if word[earlier + 1 - size] != word[end - size]:
                    break
                gap = end - size - earlier - 1
                if gap > 4 * max_piece:
                    continue
                options = [(earlier + 1, [], [])]
                for left in (3, 2, 1, 0):
                    following = []
                    for start, sizes, occurrences in options:
                        remaining = end - size - start
                        for width in range(max(1, remaining - max_piece * left),
                                           min(max_piece, remaining - left) + 1):
                            reverse_at = word.find(word[start:start + width][::-1])
                            if reverse_at >= 0:
                                following.append((start + width, sizes + [width], occurrences + [reverse_at]))
                    options = following
                if options:
                    _, sizes, occurrences = options[0]
                    return [size, earlier + 1 - size, *sizes, *occurrences]
    return None


def checked_witness(word, row):
    size, start, *rest = row
    widths, targets = rest[:4], rest[4:]
    end = start + 2 * size + sum(widths)
    if min(size, *widths) < 1 or end > len(word) or word[start:start + size] != word[end - size:end]:
        return False
    position = start + size
    for width, target in zip(widths, targets):
        if target + width > len(word) or word[position:position + width] != word[target:target + width][::-1]:
            return False
        position += width
    return True


def build():
    states = [('', 0)]
    rows = []
    longest = []
    terminals = 0
    first = 0
    for word, used in states:
        hit = search_witness(word)
        if hit:
            assert checked_witness(word, hit)
            rows.append(hit)
            terminals += 1
            continue
        assert len(word) < 30
        if len(word) > first:
            first, longest = len(word), []
        if len(word) == first:
            longest.append(word)
        child = len(states)
        rows.append([0, *(child // 32 ** digit % 32 for digit in range(4)), 0, 0, 0, 0, 0])
        states.extend((word + str(letter), max(used, letter + 1)) for letter in range(min(4, used + 1)))
    encoded = ''.join(chr(48 + value) for row in rows for value in row)
    return encoded, len(rows), terminals, first, longest


def lean_source(encoded):
    pieces = [encoded[pos:pos + 4096] for pos in range(0, len(encoded), 4096)]
    entries = ',\n'.join('  "' + piece + '"' for piece in pieces)
    return ('import Lean\n\nnamespace Reversal4\n\nset_option maxRecDepth 4096 in\n'
            'def prefixCertificate : ByteArray := (String.join [\n' + entries + '\n]).toUTF8\n\nend Reversal4\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    raw, nodes, leaves, depth, avoiders = build()
    target = Path(__file__).with_name('LowerData.lean')
    source = lean_source(raw)
    if args.write:
        target.write_text(source, encoding='utf-8', newline='\n')
    else:
        assert target.read_text(encoding='utf-8') == source
    print(f'{nodes} prefix nodes, {leaves} terminal witnesses, maximum surviving prefix length {depth}')
    print('Full-width avoiding words of maximum length, up to alphabet relabelling:', *avoiders)
    print('Certificate payload SHA-256:', hashlib.sha256(raw.encode('ascii')).hexdigest())
