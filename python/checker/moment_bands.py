"""Verify the common conditioning calculation on the upper moment band."""
import argparse
from pathlib import Path

from small_steps import HIGH_MOMENTS, verify_cover

INDICES = HIGH_MOMENTS.targets
ARCHIVE = Path(__file__).with_name("conditioning-upper.zip")


def verify_band(index=None, path=ARCHIVE, jobs=1):
    targets = None if index is None else (index,)
    verify_cover(path, HIGH_MOMENTS, targets, jobs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=int, choices=INDICES, help="verify only this readout")
    parser.add_argument("--jobs", type=int, default=1, help="number of rectangles to verify concurrently")
    args = parser.parse_args()
    verify_band(args.index, jobs=args.jobs)
