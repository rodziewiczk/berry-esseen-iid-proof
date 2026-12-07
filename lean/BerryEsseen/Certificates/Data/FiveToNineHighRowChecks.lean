module

public import BerryEsseen.Certificates.FiveToNineHighDefs

/-!
# Kernel `prawitz_kernel_rfl` High-Frequency Strip Row Certificates (`n = 5..9`)

Certifies all 16 `HighStripRowSpec` rows (`64` `G_skew`-bucketed caps) and a corrupted-cap
rejection test via pure `prawitz_kernel_rfl` kernel reduction (zero `native_decide`, zero
`MeasureTheory` imports).
-/

@[expose] public section

namespace BerryEsseen

private theorem cert_highRow_n5_0 : checkHighStripRow4 highRow_n5_0 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n5_1 : checkHighStripRow4 highRow_n5_1 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n5_2 : checkHighStripRow4 highRow_n5_2 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n5_3 : checkHighStripRow4 highRow_n5_3 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n6_0 : checkHighStripRow4 highRow_n6_0 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n6_1 : checkHighStripRow4 highRow_n6_1 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n6_2 : checkHighStripRow4 highRow_n6_2 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n7_0 : checkHighStripRow4 highRow_n7_0 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n7_1 : checkHighStripRow4 highRow_n7_1 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n7_2 : checkHighStripRow4 highRow_n7_2 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n8_0 : checkHighStripRow4 highRow_n8_0 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n8_1 : checkHighStripRow4 highRow_n8_1 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n8_2 : checkHighStripRow4 highRow_n8_2 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n9_0 : checkHighStripRow4 highRow_n9_0 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n9_1 : checkHighStripRow4 highRow_n9_1 = true := by
  prawitz_kernel_rfl

private theorem cert_highRow_n9_2 : checkHighStripRow4 highRow_n9_2 = true := by
  prawitz_kernel_rfl

theorem fiveToNineHighTable_all_checked {n : Nat} (hn5 : 5 ≤ n) (hn9 : n ≤ 9) :
    ∀ row ∈ fiveToNineHighTable n, checkHighStripRow4 row = true := by
  intro row hmem
  interval_cases n
  · simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact cert_highRow_n5_0
    · exact cert_highRow_n5_1
    · exact cert_highRow_n5_2
    · exact cert_highRow_n5_3
  · simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact cert_highRow_n6_0
    · exact cert_highRow_n6_1
    · exact cert_highRow_n6_2
  · simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact cert_highRow_n7_0
    · exact cert_highRow_n7_1
    · exact cert_highRow_n7_2
  · simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact cert_highRow_n8_0
    · exact cert_highRow_n8_1
    · exact cert_highRow_n8_2
  · simp only [fiveToNineHighTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact cert_highRow_n9_0
    · exact cert_highRow_n9_1
    · exact cert_highRow_n9_2

/-- Corrupted-certificate rejection sanity test: tightening `cap3` below the true integral fails. -/
theorem checkHighStripRow4_rejects_corrupted_cap :
    checkHighStripRow4 { highRow_n5_0 with cap3 := ⟨1, 100⟩ } = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen
