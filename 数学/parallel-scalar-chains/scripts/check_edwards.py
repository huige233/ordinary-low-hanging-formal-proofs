from itertools import product


def affine_sum(first, second, prime, twist):
    x1, y1 = first
    x2, y2 = second
    term = twist*x1*x2*y1*y2
    return ((x1*y2 + y1*x2)*pow(1 + term, -1, prime) % prime,
            (y1*y2 + x1*x2)*pow(1 - term, -1, prime) % prime)


def extended(point, scale, prime):
    x, y = point
    return tuple(coord*scale % prime for coord in (x, y, 1, x*y))


def scheduled(first, second, prime, twist):
    x1, y1, z1, t1 = first
    x2, y2, z2, t2 = second
    minus, plus = (y1-x1)*(y2-x2), (y1+x1)*(y2+x2)
    curve_term, base = 2*twist*t1*t2, 2*z1*z2
    left, right = plus-minus, plus+minus
    low, high = base-curve_term, base+curve_term
    return tuple(coord % prime for coord in (left*low, high*right, low*high, left*right))


def check():
    prime, twist = 17, 3
    points = [(x, y) for x, y in product(range(prime), repeat=2)
              if (y*y - x*x - 1 - twist*x*x*y*y) % prime == 0]
    count = 0
    for first, second, sign in product(points, points, (1, -1)):
        signed = (sign*second[0] % prime, second[1])
        expected = affine_sum(first, signed, prime, twist)
        x2, y2, z2, t2 = extended(second, 7, prime)
        answer = scheduled(extended(first, 5, prime), (sign*x2, y2, z2, sign*t2),
                           prime, twist)
        x, y, z, t = answer
        assert z and (x*y - z*t) % prime == 0
        assert (x*pow(z, -1, prime) % prime, y*pow(z, -1, prime) % prime) == expected
        count += 1
    print(f"F_{prime}, a=-1, d={twist}: {len(points)} affine points; "
          f"{count} signed projective additions OK")


if __name__ == "__main__":
    check()
