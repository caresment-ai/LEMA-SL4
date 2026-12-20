"""Independent arithmetic checks for pages 3–5 and 9. Python 3, no dependencies.

These finite examples are for readers. The general claims are proved in
the paper. Run with python3 examples.py from the package directory.
"""
from fractions import Fraction as Q
from math import factorial


def check(ok):
    if not ok:
        raise ArithmeticError('Identity failed')


def matmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def det(x):
    a, b, c, d = x
    return a*d-b*c


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y))


def rank_lists(n):
    # The upper blocks of inverse products are differences.
    N = factorial(n)
    D = [(i, 0, 0, N//i) for i in range(1, n+1)]
    E = [(0, i, N//i, 0) for i in range(1, n+1)]
    internal = cross = 0
    for points in (D, E):
        for i, x in enumerate(points):
            for j, y in enumerate(points):
                if i != j:
                    check(det(diff(y, x)) != 0)
                    internal += 1
    for x in D:
        for y in E:
            W = diff(y, x)
            a, b, c, d = W
            check(a != 0 and a*d == b*c == N)
            # U(tW)P = PH(t,0) reduces to W P22 = P11 diag(1,0).
            check(matmul(W, (1, -b, 0, a)) == matmul((a, 0, c, 1), (1, 0, 0, 0)))
            cross += 1
    print('Rank lists:', internal, 'ordered internal pairs and', cross, 'cross pairs')


def planes():
    # l(1/t) V_i^{-1} V_j l(-1/t), with the exact signs of Section 4.
    total = 0
    for t in (1, 2, 7, 101):
        for i in range(6):
            v_inv = (1+i*t, -t, -i, 1)
            for j in range(6):
                if i == j:
                    continue
                v = (1, t, j, 1+j*t)
                x = matmul(v_inv, v)
                y = matmul(matmul((1, 0, Q(1, t), 1), x), (1, 0, Q(-1, t), 1))
                check(y == (1, -(j-i)*t*t, 0, 1))
                total += 1
    print('Plane calculations:', total)


def constants():
    r = 1001
    check(Q(2*r+1, 2*r-1) <= Q(1001, 1000))
    check(Q(2*r*r, 2*r-1) <= 1002)
    check(Q(1001, 1000)**2 <= Q(101, 100))
    check(Q(1001, 1000)*1002 <= 2000)
    k = Q(400, 297)*Q(1021, 1000)*Q(101, 100)
    check(k == Q(103121, 74250) and k < Q(7, 5))
    check(Q(7, 5)**2 < Q(199, 100) < 2)
    for m in (0, 1, 7, 200, 100000):
        check(2*(1+Q(m, 200))-Q(199, 100)*(1+Q(m+1, 200)) == Q(m+1, 20000))
    print('One step:', k, '  Two steps bounded by:', Q(49, 25))


def means():
    # Coefficients of exp(x*(1-(1-w)^(2/3))), after factoring out exp(-x).
    # If d_j are the coefficients of 1-(1-w)^(2/3), differentiation gives
    # j*c_j = x * sum_{k=1}^j k*d_k*c_{j-k}.
    a = Q(2, 3)
    for x in (Q(0), Q(1, 3), Q(1), Q(9, 2)):
        d, c = [Q(0), a], [Q(1)]
        for j in range(1, 21):
            if j > 1:
                d.append(d[-1]*(j-1-a)/j)
            c.append(x*sum(k*d[k]*c[j-k] for k in range(1, j+1))/j)
            check(c[j] >= 0)
            check(sum((1-Q(k, j+1))*c[k] for k in range(j+1)) >= 1)
    check(1+Q(1, 2)*(-2) == 0)
    print('Fejer examples: 80 nonnegative-coefficient tests and one signed control')


if __name__ == '__main__':
    rank_lists(100)
    planes()
    constants()
    means()
    print('EXAMPLES_OK')
