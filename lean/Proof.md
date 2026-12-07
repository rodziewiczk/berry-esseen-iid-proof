# Guide to the proof

| Sample size | Proof |
| --- | --- |
| 1–9 | [Starting cases](BerryEsseen/Probability/SixToNineComplete.lean). A shared [conditioning step](SmallMoments/Staircase.lean) gives the bounds for [2–4](SmallMoments/TwoToFour.lean) and [5](SmallMoments/Five/Complete.lean). |
| 10–12 | [Three steps](SmallMoments/E4/Steps.lean), each assuming the bound for its immediate predecessor. |
| 13–14 | [Base assembly](BaseThroughFourteen.lean) continues the chain with the two finite panel arguments. |
| 15–18 | [Fixed-index steps](ThroughEighteen.lean) and [induction](SharpChain.lean). |
| 19 onward | [Uniform step](UniformTail/StepFromNineteen.lean) rules out a first violation at any later index. |

The [upper bound](SharpAll.lean) and the [fixed-law lower witness](BerryEsseen/Probability/BernoulliSharpness.lean) give optimality and both limits. Some older library lemmas refer to a conditional assembly at 42. The proof in `SharpChain.lean` uses the induction starting at 19.

## Appendix E.4 at ten, eleven and twelve draws

[Assembly.lean](SmallMoments/E4/Assembly.lean) works at the law and threshold of a hypothetical first violation. Write ρ for its third absolute moment and γ for its signed third moment.

1. [HighMoment.lean](SmallMoments/E4/HighMoment.lean) proves ρ < 7361/4000 using smoothing and Cantelli. The paper obtains the required ceiling from Shevtsova's affine bound. Lean proves this consequence directly.
2. For ρ < 71/50, [Below.lean](SmallMoments/E4/Below.lean) uses the bounded-support Fourier estimate already needed at 13 and 14. It leaves only ρ < 23/20 for the B0 and BN count panels. This part differs from the paper's jump argument.
3. For 71/50 ≤ ρ ≤ 7361/4000, [Coverage.lean](SmallMoments/E4/Coverage.lean) locates (γ, ρ) in one of 29 closed rectangles. [AllTables.lean](SmallMoments/E4/AllTables.lean) supplies the three CDF bounds on that rectangle. [Table.lean](SmallMoments/E4/Table.lean) specifies their common meaning.

For a worked path through the data, start at [rectangle 018](SmallMoments/E4/Rect018/Bounds.lean). Each stage checks cubic majorants against the preceding staircase. [PackedRows.lean](SmallMoments/PackedRows.lean) proves that the batched integer test implies the scalar inequalities. The proposed height vector is computed during elaboration. Lean checks every used digit, the range preventing carry or overflow, and the endpoints including atoms. [CompactWindow.lean](SmallMoments/CompactWindow.lean) proves the final comparison with the normal CDF on consecutive intervals.

The 448,576 conditioning rows are from `conditioning-compact.zip` (SHA-256 `b6123940922d56c48cd3ad7baa8ff127fe5385a90e0b66b8e0df8e84a5fead1b`). This archive is not needed to build the proof.
