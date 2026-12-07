module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_47 : SInt := ⟨false, 541873107165218078⟩
private def pu_B0_47 : SInt := ⟨false, 553402322211286549⟩
private def mu_B0_47 : SInt := ⟨false, 575999399086418321⟩

@[expose] def exp_B0_47 : DirectPanelExports1011 :=
  { dBoxHi := ⟨2973389, 2500000⟩, alInit := ⟨557497, 1000000⟩, blInit := ⟨4213907, 5000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 10000000⟩, bOutHi := ⟨false, 474857, 2500000⟩,
    hMinusOut := ⟨2044187, 1250000⟩, hPlusOut := ⟨13910067, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 3187877, 5000000⟩, fPlus := ⟨false, 4852621, 10000000⟩, fMinus := ⟨false, 6342649, 10000000⟩, qBudget := ⟨2760159, 5000000⟩ },
      { a := ⟨false, 1594027, 2500000⟩, fPlus := ⟨false, 4852857, 10000000⟩, fMinus := ⟨false, 3171519, 5000000⟩, qBudget := ⟨2760359, 5000000⟩ },
      { a := ⟨false, 5504879, 10000000⟩, fPlus := ⟨false, 1226571, 2500000⟩, fMinus := ⟨false, 6431141, 10000000⟩, qBudget := ⟨2805659, 5000000⟩ }
    ] }

private def p47_B0_t_155 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ .leafOk .leafOk)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ .leafOk .leafOk)))) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ .leafOk .leafOk)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ .leafOk .leafOk))))))) (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

private theorem p47_B0_ok_155 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_155 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_156 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ .leafOk .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ .leafOk .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ .leafOk .leafEmpty))) .leafEmpty))) .leafEmpty)

private theorem p47_B0_ok_156 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_156 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_157 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ .leafOk .leafOk) (.split 2 ⟨false, 263, 4000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ .leafOk .leafOk) (.split 2 ⟨false, 263, 4000⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ .leafOk .leafOk) (.split 2 ⟨false, 263, 4000⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 2 ⟨false, 789, 4000⟩ .leafOk .leafOk)) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk (.split 2 ⟨false, 789, 4000⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty .leafOk) .leafEmpty)))))

private theorem p47_B0_ok_157 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_157 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_158 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ .leafOk .leafOk) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty))) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ .leafOk .leafOk) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty)))))

private theorem p47_B0_ok_158 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_158 = true := by
  prawitz_kernel_rfl

private def p47_B0_t_159 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p47_B0_t_157 p47_B0_t_158

private theorem p47_B0_ok_159 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_159 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_157 p47_B0_ok_158

private def p47_B0_t_160 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p47_B0_t_156 p47_B0_t_159

private theorem p47_B0_ok_160 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p47_B0_t_160 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_156 p47_B0_ok_159

private def p47_B0_t_161 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p47_B0_t_155 p47_B0_t_160

private theorem p47_B0_ok_161 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_47 pu_B0_47 mu_B0_47 c0_B0 cap_B0 exp_B0_47 rootBox1011_B0 p47_B0_t_161 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p47_B0_ok_155 p47_B0_ok_160

def entry_B0_47 : DirectPanelEntry1011 :=
  ⟨⟨47, 100⟩, ⟨12, 25⟩, .panel 8 4 exp_B0_47 (some 72) (some 80) false p47_B0_t_161⟩

theorem entry_B0_47_bounds : entry_B0_47.pL = ⟨47, 100⟩ ∧ entry_B0_47.pU = ⟨12, 25⟩ := ⟨rfl, rfl⟩

theorem entry_B0_47_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_47 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p47_B0_ok_161 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
