#include <stdint.h>
#include <stdio.h>

enum { target = 65535, rounds = 17, budget = 20 };
static int values[budget + 1] = {1};
static int depths[budget + 1];
static uint64_t visited;

static int final_pair(int last) {
    int low = 0, high = last;
    while (low <= high) {
        int sum = values[low] + values[high];
        if (sum < target) {
            ++low;
        } else if (sum > target) {
            --high;
        } else {
            return 1;
        }
    }
    return 0;
}

static int search(int last) {
    ++visited;
    int remaining = budget - last;
    int maximum = values[last];
    if (((int64_t)maximum << remaining) < target) {
        return 0;
    }
    if (2 * maximum >= target && final_pair(last)) {
        return 1;
    }
    if (remaining == 1) {
        return 0;
    }
    int factor = 1 << (remaining - 1);
    int floor = (target + factor - 1) / factor;
    if (floor <= maximum) {
        floor = maximum + 1;
    }
    enum { capacity = (budget+1)*(budget+2)/2 };
    int candidates[capacity], earliest[capacity], count = 0;
    for (int high = last; high >= 0 && 2 * values[high] >= floor; --high) {
        for (int low = high; low >= 0; --low) {
            int sum = values[high] + values[low];
            if (sum < floor) {
                break;
            }
            int depth = 1 + (depths[high] > depths[low] ? depths[high] : depths[low]);
            if (sum >= target || depth >= rounds) {
                continue;
            }
            int slot = 0;
            while (slot < count && candidates[slot] != sum) {
                ++slot;
            }
            if (slot == count) {
                candidates[count] = sum;
                earliest[count++] = depth;
            } else if (depth < earliest[slot]) {
                earliest[slot] = depth;
            }
        }
    }
    for (int slot = 0; slot < count; ++slot) {
        values[last + 1] = candidates[slot];
        depths[last + 1] = earliest[slot];
        if (search(last + 1)) {
            return 1;
        }
    }
    return 0;
}

int main(void) {
    int feasible = search(0);
    printf("n=%d depth<=%d gates<=%d feasible=%d prefixes=%llu\n",
           target, rounds, budget, feasible, (unsigned long long)visited);
    return feasible;
}
