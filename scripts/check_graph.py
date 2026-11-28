from collections import deque


def reachable(step, radius):
    distances = {0: 0}
    frontier = deque([0])
    while frontier:
        vertex = frontier.popleft()
        if distances[vertex] == radius:
            continue
        for jump in (1, -1, step, -step):
            neighbor = vertex + jump
            if neighbor not in distances:
                distances[neighbor] = distances[vertex] + 1
                frontier.append(neighbor)
    return distances


def inspect(parameter):
    step = 2 * parameter
    radius = step - 4
    width = parameter * (step - 5) + 1
    ball = reachable(step, radius)
    maximum = max(ball)
    assert maximum == step * radius
    first_gap = next(gap for gap in range(1, maximum + 2) if gap not in ball)
    first_period = next(
        gap for gap in range(1, maximum + 2)
        if all(multiple not in ball for multiple in range(gap, maximum + 1, gap))
    )
    assert first_gap == width - 1
    assert first_period == width
    for span in range(2 * first_gap, 2 * width + 1):
        middle_points = []
        if span not in ball:
            middle_points = [
                point for point in range(first_gap, span - first_gap + 1)
                if point not in ball and span - point not in ball
            ]
        assert middle_points == ([width] if span == 2 * width else [])
    return step, radius, first_gap, first_period


def main():
    print("p  step  radius  least_gap  least_period  tight_midpoint")
    for parameter in range(4, 33):
        step, radius, gap, period = inspect(parameter)
        if parameter <= 8 or parameter == 32:
            print(f"{parameter:2} {step:5} {radius:7} {gap:10} {period:13} {period:15}")
    print("Breadth-first search verified every parameter from 4 through 32.")


if __name__ == "__main__":
    main()
