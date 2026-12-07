module

public import BerryEsseen.Certificates.FiveToNineHighDefs

/-!
# Kernel `prawitz_kernel_rfl` Compensated High-Frequency Caps for `12 ≤ n ≤ 14`

Certifies 9 `HighStripRowSpec` rows across `n ∈ {12, 13, 14}`:
- `B0 = [1, 11 / 10]` at support radius `R = 23 / 10` (`support_abs_lt_six_to_fourteen_le_11_10`),
  split into `[1, 21 / 20]` and `[21 / 20, 11 / 10]`, entailing
  `Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 69 / 200`;
- `BN = [11 / 10, 23 / 20]` at support radius `R = 12 / 5`
  (`n10_to_14_thirdAbsoluteMoment_lt_23_div_20`), entailing
  `Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 93 / 250`;
plus a formal corrupted-cap rejection control (`checkHighStripRow4_12_to_14_rejects_corrupted`).
-/

@[expose] public section

namespace BerryEsseen.Data.Finite12To14

def highRowB0Lo_n12 : HighStripRowSpec :=
  ⟨12, ⟨1, 1⟩, ⟨21, 20⟩, ⟨23, 10⟩, ⟨93, 1000⟩, ⟨93, 1000⟩, ⟨93, 1000⟩, ⟨93, 1000⟩⟩

def highRowB0Hi_n12 : HighStripRowSpec :=
  ⟨12, ⟨21, 20⟩, ⟨11, 10⟩, ⟨23, 10⟩, ⟨99, 1000⟩, ⟨99, 1000⟩, ⟨99, 1000⟩, ⟨99, 1000⟩⟩

def highRowB0Lo_n13 : HighStripRowSpec :=
  ⟨13, ⟨1, 1⟩, ⟨21, 20⟩, ⟨23, 10⟩, ⟨89, 1000⟩, ⟨89, 1000⟩, ⟨89, 1000⟩, ⟨89, 1000⟩⟩

def highRowB0Hi_n13 : HighStripRowSpec :=
  ⟨13, ⟨21, 20⟩, ⟨11, 10⟩, ⟨23, 10⟩, ⟨19, 200⟩, ⟨19, 200⟩, ⟨19, 200⟩, ⟨19, 200⟩⟩

def highRowB0Lo_n14 : HighStripRowSpec :=
  ⟨14, ⟨1, 1⟩, ⟨21, 20⟩, ⟨23, 10⟩, ⟨43, 500⟩, ⟨43, 500⟩, ⟨43, 500⟩, ⟨43, 500⟩⟩

def highRowB0Hi_n14 : HighStripRowSpec :=
  ⟨14, ⟨21, 20⟩, ⟨11, 10⟩, ⟨23, 10⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩⟩

def highRowBN_n12 : HighStripRowSpec :=
  ⟨12, ⟨11, 10⟩, ⟨23, 20⟩, ⟨12, 5⟩, ⟨53, 500⟩, ⟨53, 500⟩, ⟨53, 500⟩, ⟨53, 500⟩⟩

def highRowBN_n13 : HighStripRowSpec :=
  ⟨13, ⟨11, 10⟩, ⟨23, 20⟩, ⟨12, 5⟩, ⟨51, 500⟩, ⟨51, 500⟩, ⟨51, 500⟩, ⟨51, 500⟩⟩

def highRowBN_n14 : HighStripRowSpec :=
  ⟨14, ⟨11, 10⟩, ⟨23, 20⟩, ⟨12, 5⟩, ⟨49, 500⟩, ⟨49, 500⟩, ⟨49, 500⟩, ⟨49, 500⟩⟩

theorem cert_highRowB0Lo_n12 : checkHighStripRow4 highRowB0Lo_n12 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0Hi_n12 : checkHighStripRow4 highRowB0Hi_n12 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0Lo_n13 : checkHighStripRow4 highRowB0Lo_n13 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0Hi_n13 : checkHighStripRow4 highRowB0Hi_n13 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0Lo_n14 : checkHighStripRow4 highRowB0Lo_n14 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0Hi_n14 : checkHighStripRow4 highRowB0Hi_n14 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n12 : checkHighStripRow4 highRowBN_n12 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n13 : checkHighStripRow4 highRowBN_n13 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n14 : checkHighStripRow4 highRowBN_n14 = true := by
  prawitz_kernel_rfl

/-- Corrupted-cap rejection control at `n = 14`: tightening `cap0` below the integral is rejected. -/
theorem checkHighStripRow4_12_to_14_rejects_corrupted :
    checkHighStripRow4 { highRowB0Hi_n14 with cap0 := ⟨1, 100⟩ } = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen.Data.Finite12To14
