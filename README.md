# The sharp iid Berry–Esseen inequality

This repository contains the Lean formalization of the proof by Bartosz Kołodziejek and Kacper Rodziewicz. Start with the [six-page mathematical outline](docs/proof-outline.pdf), the [four theorem statements](lean/SharpResult.lean) or the [guide to the source](lean/Proof.md).

Since [PR #287 in Terence Tao’s Optimization Constants repository](https://github.com/teorth/optimizationproblems/pull/287), we have simplified the proof of the sharp bound and formalized the revised argument in Lean. The final manuscript is in preparation and will be posted on arXiv.

For independent copies of a real random variable with mean zero, variance one and finite third absolute moment $\rho$, write $S_n=X_1+\cdots+X_n$. For every $n\ge1$,

$$\sup_{h\in\mathbb R}\left|\Pr(S_n\le h)-\Phi(h/\sqrt n)\right|
\le \frac{C_E\rho}{\sqrt n},\qquad C_E=\frac{3+\sqrt{10}}{6\sqrt{2\pi}}.$$

The constant is optimal. The optimal constants at fixed sample size tend to $C_E$, and one fixed standardized Bernoulli law attains that limit asymptotically.

## Rebuild on Linux or WSL2

Install Git, [Elan](https://github.com/leanprover/elan) and GNU coreutils. On WSL2 use the Linux filesystem for the checkout. Allow about 80 GB of free disk space. From a fresh checkout run

```sh
cd lean
BASE_JOBS=5 JOBS=5 sh verify.sh
```

The script verifies the fingerprint of the proof and its inputs, fetches the pinned Mathlib dependency cache, builds the project and runs the final axiom audit. It prints `PASS - sharp iid inequality, optimality and both limits.` Rerunning the command in the same directory reuses completed modules. The Lean proof includes its own witnesses and runs without Python.

The **authors' clean build plus audit took 3 h 55 min 51 s** on 64 Azure vCPUs and 256 GiB RAM. For a five-worker, 24 GB laptop, budget roughly **40–60 hours**. This is a planning estimate based on 173 CPU-hours in the measured run. Processor speed, sustained parallelism and memory pressure can change it substantially. [Build record](verification/README.md) · [Lean output](verification/build.log)

## Inspect the evidence

- [Proof guide](lean/Proof.md) follows the base through fourteen, four fixed-index implications and the uniform step from nineteen.
- [Python reproduction](python/README.md) includes the exact-arithmetic checkers and their witness tables. The paper and the Lean proof use different intermediate bounds in some small cases.
- Download the compiled Linux modules from the [GitHub release](https://github.com/rodziewiczk/berry-esseen-iid-proof/releases/tag/v2026.12.07). The [restore instructions](verification/README.md#inspect-the-compiled-modules) show how to join the 22 parts and verify the [SHA-256 checksum](verification/build.sha256).
