"""Verify the conditioning proof at 10, 11 and 12 on the support [-4,4]."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from fractions import Fraction as Q
import json
from pathlib import Path
import zipfile

from contact import ray_excluded
from small_steps import (
    MOMENT_UNIT,
    UNIT,
    MomentBox,
    ceil_div,
    check_partition,
    normal_lower,
    require,
    target,
)


LOWER, UPPER = 14200, 18403  # units of 1/10000, upper endpoint rounded out
TARGETS = (10, 11, 12)


def verify_support():
    """At a first violation, apply the two outward contact tests once for all laws."""
    rho = Q(UPPER, MOMENT_UNIT)
    require(45 * rho**2 < 169, "the moment inequality must give |beta| < 2/3")
    for sign in (-1, 1):
        require(
            ray_excluded(Q(4), sign > 0, rho, Q(2 * sign, 3), 10, use_heat_bound=True),
            "contact fails to exclude a support ray",
        )


def check_row(m, h, coeffs, claimed, moments, cost, d, previous):
    """Test the proposed upper CDF ordinate on both halves of the support."""
    linear, quadratic, signed_cube, absolute_cube = coeffs
    den = 3 * d**3
    allowance = den * (claimed * MOMENT_UNIT - moments.expectation(coeffs))

    def height(i, endpoint=False):
        if m == 1:
            # A point uses the closed event. On (i/d,j/d] the point i/d is absent.
            return UNIT * int(i <= h if endpoint else i < h)
        origin, old = previous
        index = h - i - origin
        require(0 <= index < len(old), "missing predecessor threshold")
        return old[index]

    for sign, first, last in ((-1, -4 * d, 0), (1, 0, 4 * d)):
        a = linear * d * d
        b = quadratic * d
        c = signed_cube + sign * (absolute_cube + cost)

        def ordinates(i):
            # At x=i/d these are den*p(x) and den*p'(x)/(3*d).
            return 3 * i * (a + i * (b + i * c)), a + 2 * i * b + 3 * i * i * c

        endpoint = first if sign < 0 else last
        value, _ = ordinates(endpoint)
        require(
            (den * height(endpoint, True) - value) * MOMENT_UNIT <= allowance,
            "possible atom at a support endpoint",
        )
        stack = [(first, last, *ordinates(first), *ordinates(last))]
        while stack:
            i, j, p, dp, q, dq = stack.pop()
            width = j - i
            lower = min(p, p + width * dp, q - width * dq, q)
            if (den * height(i) - lower) * MOMENT_UNIT <= allowance:
                continue
            require(width > 1, "cubic misses a CDF step")
            k = (i + j) // 2
            pk, dk = ordinates(k)
            stack.extend(((i, k, p, dp, pk, dk), (k, j, pk, dk, q, dq)))


def elementary_cdf_bound(m, h, d):
    """Bound the raw CDF at h/d by the support, Cantelli or total probability."""
    if h < -4 * m * d:
        return 0
    if h >= 0:
        return UNIT
    return ceil_div(UNIT * m * d * d, m * d * d + h * h)


def verify_table(record):
    """Reconstruct the twelve staircases, starting from the closed event at zero."""
    box = MomentBox(*record["box"])
    d, cost, stages = record["mesh"], record["charge"], record["rows"]
    require(
        type(d) is int and 0 < d <= 2048 and type(cost) is int and cost >= 0,
        "invalid mesh or charge",
    )
    require(
        len(stages) == 12 and LOWER <= box.rho_low <= box.rho_high <= UPPER,
        "wrong stage count or moment range",
    )
    previous = None
    slacks = {}
    for m, rows in enumerate(stages, 1):
        start, end = (-10 - 4 * (12 - m)) * d, (5 + 4 * (12 - m)) * d
        charge = ceil_div(-m * cost * box.rho_low, MOMENT_UNIT)
        current = [elementary_cdf_bound(m,h,d) + charge for h in range(start, end+1)]
        for row in rows:
            h, *coeffs, claimed = row
            require(
                len(coeffs) == 4
                and all(type(x) is int for x in row)
                and start <= h <= end,
                "invalid cubic row",
            )
            check_row(m, h, coeffs, claimed, box, cost, d, previous)
            current[h - start] = min(current[h - start], claimed)
        for j in reversed(range(len(current) - 1)):
            current[j] = min(current[j], current[j + 1])
        if m in TARGETS:
            allowance = target(m)
            extra = (allowance - Q(m * cost, UNIT)) * Q(box.rho_low, MOMENT_UNIT)
            require(
                extra >= 0
                and Q(m, m + 100) <= allowance
                and 1 - normal_lower(m, Q(5)) <= allowance,
                "uncovered tail or excess charge",
            )
            slacks[m] = min(
                max(Q(0), normal_lower(m, Q(h, d)))
                + extra
                - Q(current[h + 1 - start], UNIT)
                for h in range(-10 * d, 5 * d)
            )
            require(slacks[m] > 0, "upper CDF misses the target")
        previous = start, current
    return box, slacks, sum(map(len, stages))


def verify_member(task):
    path, name = task
    with zipfile.ZipFile(path) as archive:
        return verify_table(json.loads(archive.read(name)))


def verify_archive(path, jobs):
    verify_support()
    require(type(jobs) is int and jobs > 0, "positive worker count required")
    with zipfile.ZipFile(path) as archive:
        names = archive.namelist()
    require(names and len(set(names)) == len(names), "invalid archive inventory")
    tasks = [(path, n) for n in sorted(names)]
    with ProcessPoolExecutor(jobs) if jobs > 1 else nullcontext() as pool:
        results = list(
            pool.map(verify_member, tasks) if pool else map(verify_member, tasks)
        )
    boxes = [box for box, _, _ in results]
    covered, excluded = check_partition(boxes, Q(UPPER, MOMENT_UNIT), LOWER)
    for m in TARGETS:
        gap = min(s[m] for _, s, _ in results)
        lower = Q((gap * 10**8).__floor__(), 10**8)
        print(
            f"PASS n {m} rectangles {len(boxes)} covered/excluded {covered} {excluded} "
            f"minimum raw slack {lower}",
            flush=True,
        )
    print(
        f"Conditioning tables: {len(boxes)}. Certified cubic rows: {sum(v for _, _, v in results)}."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--data",
        type=Path,
        default=Path(__file__).with_name("conditioning-compact.zip"),
    )
    p.add_argument("--jobs", type=int, default=1)
    args = p.parse_args()
    verify_archive(args.data, args.jobs)
