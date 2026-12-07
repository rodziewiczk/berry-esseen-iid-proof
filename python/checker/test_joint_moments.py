"""Exact finite-law and independent vertex tests for the joint moment calculation."""
import unittest
from fractions import Fraction as Q
from itertools import combinations

from exact import Interval
from enclosures import NoiseTriangle
from joint_moments import intersect_simplex, moment_inequalities, trial_costs
from test_geometry import expect, laws


def intersection_of_four(rows):
    matrix = [[*(Q(x) for x in slope), -Q(intercept)] for intercept,*slope in rows]
    for column in range(4):
        pivot = next((i for i in range(column,4) if matrix[i][column]), None)
        if pivot is None:
            return None
        matrix[column],matrix[pivot] = matrix[pivot],matrix[column]
        row = [a/matrix[column][column] for a in matrix[column]]
        for i, current in enumerate(matrix):
            if i != column:
                matrix[i] = [a-current[column]*b for a,b in zip(current,row)]
        matrix[column] = row
    return tuple(line[-1] for line in matrix)


class JointMomentTests(unittest.TestCase):
    def test_trial_fourth_moment_against_independent_sum(self):
        n,k = 9,4
        p = Q(2,5)
        c = Q(3,5)
        lower = {Q(-1,4):Q(2,5), Q(1,6):Q(3,5)}
        upper = {Q(-1,8):Q(4,5), Q(1,2):Q(1,5)}
        coords = tuple(n*prob*expect(law,lambda x: x**power)
                       for power in (2,3) for prob,law in ((1-p,lower),(p,upper)))
        amount = coords[0]+coords[1]
        box = NoiseTriangle(p,p,Q(1,4),Q(1,2),amount,c,1,1,amount,amount)
        d = k-n*p
        singleton = lambda x: Interval(x,x)
        costs = trial_costs(n,box,singleton(d),singleton(d),singleton(1),[coords])
        law_sum = {Q(0):Q(1)}
        for law in [lower]*(n-k)+[upper]*k:
            result = {}
            for x,px in law_sum.items():
                for y,py in law.items():
                    result[x+y] = result.get(x+y,0)+px*py
            law_sum = result
        for _,_,variance,skew,upper_fourth in costs:
            self.assertEqual(variance,expect(law_sum,lambda x: (x/c)**2))
            self.assertEqual(skew,expect(law_sum,lambda x: (x/c)**3))
            self.assertGreaterEqual(upper_fourth,expect(law_sum,lambda x: (x/c)**4))

    def test_vertices_against_all_four_hyperplane_intersections(self):
        origin = (Q(0),)*4
        basis = [tuple(Q(i==j) for j in range(4)) for i in range(4)]
        simplex = [(Q(0),*row) for row in basis] + [(Q(1), *(-Q(1),)*4)]
        cuts = [(-Q(1,3),1,1,0,0), (Q(1,5),0,-1,0,0),
                (-Q(1,7),0,1,2,1), (Q(1,4),0,0,-1,0)]
        bounds = simplex+cuts
        vertices = set()
        for four in combinations(bounds,4):
            point = intersection_of_four(four)
            if point and all(a+sum(s*t for s,t in zip(row,point))>=0 for a,*row in bounds):
                vertices.add(point)
        self.assertGreater(len(vertices),5)
        actual = set(intersect_simplex([origin,*basis],cuts))
        self.assertEqual(actual,vertices)

    def test_exact_conditional_moments_satisfy_all_six_cuts(self):
        for law in laws():
            if 0 in law:
                continue
            n = 8
            p = expect(law,lambda x: int(x>0))
            q = 1-p
            mean = expect(law,lambda x: max(0,x))
            spacing = mean/(p*q)
            def centered(x):
                return x/spacing-(q if x>0 else -p)
            coords = tuple(n*expect(law, lambda x: centered(x)**power if (x>0)==upper else 0)
                           for power in (2,3) for upper in (False,True))
            v0,v1,_,_ = coords
            self.assertEqual(p*q+(v0+v1)/n,1/spacing**2)
            moments = [expect(law,f) for f in (lambda x: abs(x)**3,lambda x: x*abs(x),lambda x:x**3)]
            bands = tuple(Interval(y,y) for y in moments)
            # The intercepts of the variance simplex must contain the total noise.
            bounds = moment_inequalities(n,Interval(p,p),(v0+v1,v0+v1),bands)
            for intercept,*slope in bounds:
                self.assertGreaterEqual(intercept+sum(a*b for a,b in zip(slope,coords)),0)
