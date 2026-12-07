#!/bin/sh
# Run in a fresh checkout to rebuild every project module.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
base=${BASE_JOBS:-6}
rest=${JOBS:-8}
for jobs in "$base" "$rest"; do
    case "$jobs" in ''|*[!0-9]*|0*) echo "Expected a positive worker count" >&2; exit 2 ;; esac
done

# Commit-independent fingerprint of the proof, audit, witnesses and build configuration.
expected=6a91e80b9c610ec4f9b5d6b062f204c0807b6604c583380050a4fd3605ff3819
actual=$(
    find . \( -name .lake -o -name .git \) -prune -o -type f \
        \( -name '*.lean' -o -name '*.txt' -o -name lake-manifest.json \
           -o -name lakefile.toml -o -name lean-toolchain \) -print0 |
    LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d ' ' -f 1
)
if [ "$actual" != "$expected" ]; then
    echo "Proof files differ from the frozen snapshot." >&2
    exit 1
fi
echo "Proof input SHA-256 $actual"

if [ -e .lake/build ]; then
    echo "Reusing project modules from this directory."
else
    echo "Starting with an empty project build directory."
fi
if [ -e .git ]; then git rev-parse HEAD; fi
lake --version
if [ "${MATHLIB_CACHE:-get}" = get ]; then
    LEAN_NUM_THREADS="$base" lake exe cache get
fi

echo "Phase 1/3 - base through fourteen ($base workers)"
LEAN_NUM_THREADS="$base" lake --no-cache build --fail-fast +BaseThroughFourteen
echo "Phase 2/3 - all sample sizes ($rest workers)"
LEAN_NUM_THREADS="$rest" lake --no-cache build --fail-fast +SharpResult
echo "Phase 3/3 - theorem statements, proof references and axioms"
LEAN_NUM_THREADS=1 lake --no-cache env lean -j1 Audit.lean
echo "PASS - sharp iid inequality, optimality and both limits."
