module

public import BerryEsseen.Certificates.FiveToNineHighDefs

/-!
# Kernel `prawitz_kernel_rfl` Compensated High-Frequency Caps for `15 ≤ n ≤ 19` (`R = 3`)

Certifies all 10 `HighStripRowSpec` rows (`n ∈ {15, 16, 17, 18, 19}` across `B0 = [1, 11/10]`
and `BN = [11/10, 23/20]` with uniform support radius `R = 3`), entailing
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 191 / 500` on `B0` and
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 409 / 1000` on `BN`, plus a formal
corrupted-cap rejection control (`checkHighStripRow4_15_to_19_rejects_corrupted`).
-/

@[expose] public section

namespace BerryEsseen.Data.Finite15To19

def highRowB0_n15 : HighStripRowSpec :=
  ⟨15, ⟨1, 1⟩, ⟨11, 10⟩, ⟨3, 1⟩, ⟨9, 100⟩, ⟨9, 100⟩, ⟨9, 100⟩, ⟨9, 100⟩⟩

def highRowB0_n16 : HighStripRowSpec :=
  ⟨16, ⟨1, 1⟩, ⟨11, 10⟩, ⟨3, 1⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩⟩

def highRowB0_n17 : HighStripRowSpec :=
  ⟨17, ⟨1, 1⟩, ⟨11, 10⟩, ⟨3, 1⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩⟩

def highRowB0_n18 : HighStripRowSpec :=
  ⟨18, ⟨1, 1⟩, ⟨11, 10⟩, ⟨3, 1⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩⟩

def highRowB0_n19 : HighStripRowSpec :=
  ⟨19, ⟨1, 1⟩, ⟨11, 10⟩, ⟨3, 1⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩, ⟨7, 80⟩⟩

def highRowBN_n15 : HighStripRowSpec :=
  ⟨15, ⟨11, 10⟩, ⟨23, 20⟩, ⟨3, 1⟩, ⟨19, 200⟩, ⟨19, 200⟩, ⟨19, 200⟩, ⟨19, 200⟩⟩

def highRowBN_n16 : HighStripRowSpec :=
  ⟨16, ⟨11, 10⟩, ⟨23, 20⟩, ⟨3, 1⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩⟩

def highRowBN_n17 : HighStripRowSpec :=
  ⟨17, ⟨11, 10⟩, ⟨23, 20⟩, ⟨3, 1⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩⟩

def highRowBN_n18 : HighStripRowSpec :=
  ⟨18, ⟨11, 10⟩, ⟨23, 20⟩, ⟨3, 1⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩⟩

def highRowBN_n19 : HighStripRowSpec :=
  ⟨19, ⟨11, 10⟩, ⟨23, 20⟩, ⟨3, 1⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩, ⟨23, 250⟩⟩

theorem cert_highRowB0_n15 : checkHighStripRow4 highRowB0_n15 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0_n16 : checkHighStripRow4 highRowB0_n16 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0_n17 : checkHighStripRow4 highRowB0_n17 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0_n18 : checkHighStripRow4 highRowB0_n18 = true := by
  prawitz_kernel_rfl

theorem cert_highRowB0_n19 : checkHighStripRow4 highRowB0_n19 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n15 : checkHighStripRow4 highRowBN_n15 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n16 : checkHighStripRow4 highRowBN_n16 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n17 : checkHighStripRow4 highRowBN_n17 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n18 : checkHighStripRow4 highRowBN_n18 = true := by
  prawitz_kernel_rfl

theorem cert_highRowBN_n19 : checkHighStripRow4 highRowBN_n19 = true := by
  prawitz_kernel_rfl

/-- Corrupted-cap rejection control at `n = 19`: tightening `cap0` below the integral is rejected. -/
theorem checkHighStripRow4_15_to_19_rejects_corrupted :
    checkHighStripRow4 { highRowB0_n19 with cap0 := ⟨1, 100⟩ } = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen.Data.Finite15To19
