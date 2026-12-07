# The sharp iid Berry–Esseen inequality

This branch formalizes the sharp iid inequality proved by Bartosz Kołodziejek and Kacper Rodziewicz. It reuses the analytic library and the indicated finite panels from the earlier Lean development. The proof and certificate implementations were developed with AI assistance.

For iid mean-zero, variance-one summands with finite third absolute moment $\rho$ and every $n \ge 1$, the sharp bound is

$$
\sup_{x\in\mathbb R} \left|\Pr\{(X_1+\cdots+X_n)/\sqrt n \le x\}-\Phi(x)\right|
  \le C_E \frac{\rho}{\sqrt n}, \qquad
C_E=\frac{3+\sqrt{10}}{6\sqrt{2\pi}}.
$$

[SharpResult.lean](SharpResult.lean) proves this bound, the optimality of $C_E$ and the convergence $C_n \to C_E$. It bundles the three conclusions as `BerryEsseen.fullManuscriptStatement`. A fourth theorem shows that the normalized scores of a single fixed Bernoulli law tend to $C_E$.

## Reproduce the proof

On Linux or WSL2, install Git and Elan, then run this in a fresh checkout or extracted source archive.

```sh
sh verify.sh
```

The [script](verify.sh) verifies the input fingerprint, fetches the pinned Mathlib cache and builds every project module. It finishes with the [theorem and axiom audit](Audit.lean) and prints `PASS`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Allow 24 GB RAM and 80 GB free disk. The defaults are 6 workers through index 14 and 8 thereafter. To reduce concurrency, use `BASE_JOBS=3 JOBS=4 sh verify.sh`. Rerunning in the same directory resumes completed work. Use `MATHLIB_CACHE=skip` only if the pinned packages are already built.

## Read the proof

The [proof guide](Proof.md) maps the sample sizes to the Lean theorems, explains the differences from the manuscript and traces one certificate from its rows to a probability bound. All witnesses are included. Lean checks them in the kernel. No Python or external proof repository is required.
