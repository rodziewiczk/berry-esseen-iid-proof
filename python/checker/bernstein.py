"""Exact Bernstein bounds on a rational interval or the closed unit square."""
from fractions import Fraction
from math import comb
from functools import lru_cache


class Polynomial:
    """A bivariate polynomial in the two unit-square coordinates."""
    def __init__(self, value):
        if isinstance(value, Polynomial):
            self.terms = value.terms
        elif isinstance(value, dict):
            self.terms = {index: weight for index, weight in value.items() if weight}
        else:
            self.terms = {(0, 0): value} if value else {}

    def __add__(self, other):
        result = self.terms.copy()
        for index, weight in Polynomial(other).terms.items():
            result[index] = result.get(index, 0) + weight
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({index: -value for index, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-Polynomial(other))

    def __rsub__(self, other):
        return Polynomial(other) + (-self)

    def __mul__(self, other):
        result = {}
        for (i, j), a in self.terms.items():
            for (s, t), b in Polynomial(other).terms.items():
                index = i+s, j+t
                result[index] = result.get(index, 0) + a*b
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        if not isinstance(exponent, int) or exponent < 0:
            raise ValueError("a polynomial exponent must be a nonnegative integer")
        if exponent == 0:
            return Polynomial(1)
        if exponent == 1:
            return self
        half = self ** (exponent // 2)
        square = half * half
        return square * self if exponent % 2 else square


def _weights(degree, largest_power):
    return [
        [Fraction(comb(i, j), comb(degree, j)) for j in range(min(largest_power, i)+1)]
        for i in range(degree+1)
    ]


def bernstein_rows(poly, degree_p, degree_z):
    """Coefficients across the second coordinate, one row per first-coordinate basis function."""
    degree_i = max((i for i, j in poly.terms), default=0)
    degree_j = max((j for i, j in poly.terms), default=0)
    if degree_p < degree_i or degree_z < degree_j:
        raise ValueError("requested Bernstein degree is below the polynomial degree")
    p_weights = _weights(degree_p, degree_i)
    z_weights = _weights(degree_z, degree_j)
    for p_row in p_weights:
        one_variable = [sum(w*poly.terms.get((i, j), 0) for i, w in enumerate(p_row))
                        for j in range(degree_j+1)]
        yield tuple(sum(w*a for w,a in zip(z_row,one_variable)) for z_row in z_weights)


def bernstein_min(poly, degree_p, degree_z):
    """Minimum tensor Bernstein coefficient at the stated bidegree."""
    return min(min(row) for row in bernstein_rows(poly,degree_p,degree_z))


@lru_cache(maxsize=2048)
def bernstein_matrix(left, right):
    """Quartic Bernstein ordinates on [left,right] from ordinary power coefficients."""
    return tuple(tuple(
        sum(Fraction(comb(j,k)*comb(i,k),comb(4,k))*left**(j-k)*(right-left)**k
            for k in range(min(i,j)+1))
        for j in range(5)) for i in range(5))

def lower_bound(poly, left, right):
    return min(sum(value*weight for value,weight in zip(poly,row))
               for row in bernstein_matrix(left,right))
