from argparse import ArgumentParser
from functools import cache
from math import inf

from check_chains import next_states, outputs


def last_layer_cost(states, signed, width, ceiling):
    held = [0] * (ceiling + 1)
    available = [0] * (ceiling + 1)
    cost_rows = {}
    for index, stock in enumerate(states):
        row = 1 << index
        cost = len(stock) - 1
        cost_rows[cost] = cost_rows.get(cost, 0) | row
        for value in stock:
            held[value] |= row
        for value in stock | outputs(stock, signed):
            available[value] |= row
    by_cost = sorted(cost_rows.items())
    all_rows = (1 << len(states)) - 1

    @cache
    def cost_for(targets):
        eligible = all_rows
        required_new = 0
        possible_old = []
        for value in targets:
            eligible &= available[value]
            if not eligible:
                return inf
            if held[value]:
                possible_old.append(value)
            else:
                required_new += 1

        at_most = [eligible]
        for value in possible_old:
            previous = at_most
            at_most = [previous[0] & held[value]]
            for extra in range(1, len(previous)):
                at_most.append((previous[extra] & held[value]) | previous[extra - 1])
            at_most.append(eligible)

        best = inf
        for extra, rows in enumerate(at_most):
            fresh = required_new + extra
            if width is not None and fresh > width:
                break
            for paid, bucket in by_cost:
                if rows & bucket:
                    best = min(best, paid + fresh)
                    break
        return best

    return cost_for


@cache
def sources(signed, previous_max, value):
    choices = []
    if value <= previous_max:
        choices.append((0, (value,)))
    if value % 2 == 0:
        choices.append((1, (value // 2,)))
    for left in range(max(1, value - previous_max), (value - 1) // 2 + 1):
        choices.append((1, (left, value - left)))
    if signed:
        for left in range(1, previous_max - value + 1):
            choices.append((1, (left, left + value)))
    return choices


def budget_solver(signed, width):
    stocks = {frozenset({1})}
    prefix = {}
    for depth in range(1, 6):
        prefix[depth] = last_layer_cost(stocks, signed, width, 2**depth)
        if depth < 5:
            stocks = next_states(stocks, signed, width)

    @cache
    def fits(depth, targets, budget):
        if not targets:
            return budget >= 0
        previous_max = 2**(depth - 1)
        forced = sum(value > previous_max for value in targets)
        if width is not None and forced > width:
            return False
        path = (targets[-1] - 1).bit_length()
        if budget < max(len(targets), path + max(0, forced - 1)):
            return False
        if depth <= 5:
            return prefix[depth](targets) <= budget
        if len(targets) > 1 and any(not fits(depth, (value,), budget) for value in targets):
            return False

        order = sorted(targets, key=lambda v: (v <= previous_max, len(sources(signed, previous_max, v))))

        def choose(index, operands, paid):
            for charge, inputs in sources(signed, previous_max, order[index]):
                spent = paid + charge
                if width is not None and spent > width:
                    continue
                required = operands.union(inputs) - {1}
                pending = max(0, forced - index - 1)
                if not fits(depth - 1, tuple(sorted(required)), budget - spent - pending):
                    continue
                if index + 1 == len(order) or choose(index + 1, required, spent):
                    return True
            return False

        return choose(0, frozenset(), 0)

    return fits


def compare(signed, max_depth):
    two = budget_solver(signed, 2)
    free = budget_solver(signed, None)
    for depth in range(1, max_depth + 1):
        one_lane = two_lanes = 0
        gaps = []
        for target in range(2**(depth - 1) + 1, 2**depth + 1):
            demands = (target,)
            upper = max(depth, 2*depth - 2)
            narrow_cost = next(cost for cost in range(depth, upper + 1) if two(depth, demands, cost))
            if free(depth, demands, narrow_cost - 1):
                free_cost = next(cost for cost in range(depth, narrow_cost) if free(depth, demands, cost))
                gaps.append((target, narrow_cost, free_cost))
            elif narrow_cost == depth:
                one_lane += 1
            else:
                two_lanes += 1
        yield depth, one_lane, two_lanes, gaps


def main():
    parser = ArgumentParser(description='Compare two lanes with unrestricted minimum-depth work for every target.')
    parser.add_argument('--max-depth', type=int, default=10)
    parser.add_argument('--model', choices=('pure', 'signed', 'both'), default='both')
    args = parser.parse_args()
    if args.max_depth < 1:
        parser.error('maximum depth must be positive')
    print('model   depth  minimum lanes for optimal work:  1    2   >2')
    for model in ('pure', 'signed'):
        if args.model not in (model, 'both'):
            continue
        for depth, one, two, gaps in compare(model == 'signed', args.max_depth):
            print(f'{model:6}  {depth:5}  {one:34} {two:4} {len(gaps):4}', flush=True)
            for target, limited, free in gaps:
                print(f'  n={target}: width two {limited}, unrestricted {free}')


if __name__ == '__main__':
    main()
