"""Export an accepted fixed-jump polynomial as canonical ASCII rational numbers."""
from collections import Counter
from fractions import Fraction as Q
import json
import sys

from enclosures import NoiseTriangle
from exact import Interval
from fixed_jump import compare_at_counts


def measured_example():
    """The input box of the fixed-jump regression test, before phase subdivision."""
    return NoiseTriangle(p_low=Q(1, 5), p_high=Q(169, 840),
                         outward_left=Q('.62642'), outward_right=Q('.8819'),
                         noise=Q('.27857'), separation=Q('.85603'),
                         threshold_minus=Q('.68699'), threshold_plus=Q('-.61222'),
                         lower_noise=Q('.27857'), upper_noise=Q('.1189'),
                         rho_lower=Q(173303, 96000))


def cluster_row(vertices):
    """Encode four corners by two variance factors and two priced support endpoints."""
    size, variance_lo, x_lo, price_lo = vertices[0]
    variance_hi = vertices[1][1]
    _, _, x_hi, price_hi = vertices[2]
    corners = tuple((size, variance, x, price)
                    for x, price in ((x_lo, price_lo), (x_hi, price_hi))
                    for variance in (variance_lo, variance_hi))
    if corners != vertices:
        raise ValueError("the four corners do not form the expected cluster rectangle")
    return size, variance_lo, variance_hi, x_lo, x_hi, price_lo, price_hi


def phase_bytes():
    source = measured_example()
    accepted = []

    def record(k, cell, phase, witness):
        if (k, cell.p_low, cell.p_high, phase) != (
                3, source.p_low, source.p_high, Interval(Q(-1, 2), Q(0))):
            raise ValueError("unexpected count, probability strip or phase in this example")
        accepted.append(witness)

    result = compare_at_counts(source, 15, adjacent_counts=True, on_triangle=record)
    if result is None or result[0] != {"measured moment: outgoing square": 1, "no integer count": 1}:
        raise ValueError("the complete example did not pass by the recorded route")
    witness, = accepted
    return encode(witness)


def encode(witness):
    if len(witness.vertices) != 8:
        raise ValueError("expected two clusters with four vertices each")
    rows = (witness.phase, (*witness.gain, witness.credit), witness.majorant,
            cluster_row(witness.vertices[:4]), cluster_row(witness.vertices[4:]))
    return "".join(" ".join(str(Q(x)) for x in row) + "\n" for row in rows).encode("ascii")


def grid_record():
    """First measured outgoing square at count three in production strip 168."""
    from check import FIXED, project_moments, verify_rays, verify_strips
    cover = FIXED[15]
    verify_rays(cover.floor, cover.moment_cap, cover.support_radius, use_heat_bound=cover.use_heat_bound)
    strips = tuple(Interval(Q(0), Q(1)).split(cover.probability_strips))
    sources = project_moments(cover, strips, Counter())
    index = 168
    chosen = []

    def select(k, cell, phase, witness):
        if chosen or k != 3 or witness.family != "outgoing square" or witness.credit <= 0:
            return
        attributes = {key: str(value) for key, value in vars(cell).items()
                      if value is not None and value != ()}
        chosen.append((witness, dict(n=cover.floor, strip=index, k=k, family=witness.family,
                                     phase=[str(phase.lo), str(phase.hi)], box=attributes)))

    counts, families, _ = verify_strips(cover, [(strips[index], sources[index])], False, on_triangle=select)
    (witness, origin), = chosen
    origin["projected_rows_in_strip"] = len(sources[index])
    origin["verified_boxes_in_strip"] = counts["verified binomial enclosures"]
    origin["phase_counts_in_strip"] = dict(families)
    return encode(witness), (json.dumps(origin, sort_keys=True, indent=2) + "\n").encode("ascii")


if __name__ == "__main__":
    sys.stdout.buffer.write(phase_bytes())
