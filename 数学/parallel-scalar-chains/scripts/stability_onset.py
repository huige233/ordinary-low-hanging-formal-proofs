from argparse import ArgumentParser

from check_chains import BAND_LIMIT, last_round, near_ceiling_solver, next_states


def threshold(deficit):
    return 5 * deficit.bit_length() + 1


def onsets(deficits, signed, width):
    states = {frozenset({1})}
    early = {}
    for depth in range(1, 5):
        needed = [d for d in deficits if d.bit_length() + 1 <= depth]
        if needed:
            best = last_round(states, signed)
            early.update({(depth, d): best[2**depth - d] for d in needed})
        states = next_states(states, signed, width)
    solve = near_ceiling_solver(states, signed, width)
    for deficit in deficits:
        first = deficit.bit_length() + 1
        bound = threshold(deficit)
        end = min(7, bound) if deficit <= BAND_LIMIT else bound
        values = [early[depth, deficit] if depth < 5 else solve(depth, frozenset({deficit}))
                  for depth in range(first, end + 1)]
        onset = first
        for depth, (before, after) in enumerate(zip(values, values[1:]), first):
            if after != before + 2:
                onset = depth + 1
        constant = 2*end - values[-1]
        yield deficit, first, values[0], onset, constant


def main():
    parser = ArgumentParser(description='Find the first stable minimum depth for a fixed positive deficit.')
    parser.add_argument('deficits', nargs='+', type=int)
    parser.add_argument('--width', type=int, help='maximum gates per round (default: unrestricted)')
    parser.add_argument('--threshold-only', action='store_true', help='print the proven general bound without searching')
    args = parser.parse_args()
    if min(args.deficits) <= 0:
        parser.error('deficits must be positive')
    if args.width is not None and args.width < 2:
        parser.error('the stability theorem requires width at least two')
    if args.threshold_only:
        for deficit in args.deficits:
            print(f'd={deficit}  K={threshold(deficit)}')
        return
    print('deficit  model         width       first  W(first)  onset  eventual work')
    for signed in (False, True):
        mode = 'add/subtract' if signed else 'add only'
        for deficit, first, work, onset, constant in onsets(args.deficits, signed, args.width):
            print(f'{deficit:7}  {mode:12}  {args.width or "unbounded":9}  '
                  f'{first:5}  {work:8}  {onset:5}  2k-{constant}')


if __name__ == '__main__':
    main()
