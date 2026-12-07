module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_57 : SInt := ⟨false, 657165257625902776⟩
private def pu_B0_57 : SInt := ⟨false, 668694472671971247⟩
private def mu_B0_57 : SInt := ⟨false, 570783480635943845⟩

@[expose] def exp_B0_57 : DirectPanelExports1011 :=
  { dBoxHi := ⟨1726989, 2500000⟩, alInit := ⟨9682507, 10000000⟩, blInit := ⟨4072591, 5000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 5000000⟩, bOutHi := ⟨false, 633143, 10000000⟩,
    hMinusOut := ⟨10334787, 10000000⟩, hPlusOut := ⟨2696583, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 4251699, 10000000⟩, fPlus := ⟨false, 2460841, 5000000⟩, fMinus := ⟨false, 4373091, 10000000⟩, qBudget := ⟨2653177, 5000000⟩ },
      { a := ⟨false, 265741, 625000⟩, fPlus := ⟨false, 2460973, 5000000⟩, fMinus := ⟨false, 874671, 2000000⟩, qBudget := ⟨2653377, 5000000⟩ },
      { a := ⟨false, 3241189, 10000000⟩, fPlus := ⟨false, 4981629, 10000000⟩, fMinus := ⟨false, 4433039, 10000000⟩, qBudget := ⟨2698677, 5000000⟩ }
    ] }

private def p57_B0_t_743 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk)))))) (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty)))

private theorem p57_B0_ok_743 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_57 pu_B0_57 mu_B0_57 c0_B0 cap_B0 exp_B0_57 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p57_B0_t_743 = true := by
  prawitz_kernel_rfl

private def p57_B0_t_744 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty)))

private theorem p57_B0_ok_744 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_57 pu_B0_57 mu_B0_57 c0_B0 cap_B0 exp_B0_57 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p57_B0_t_744 = true := by
  prawitz_kernel_rfl

private def p57_B0_t_745 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p57_B0_t_743 p57_B0_t_744

private theorem p57_B0_ok_745 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_57 pu_B0_57 mu_B0_57 c0_B0 cap_B0 exp_B0_57 rootBox1011_B0 p57_B0_t_745 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p57_B0_ok_743 p57_B0_ok_744

def entry_B0_57 : DirectPanelEntry1011 :=
  ⟨⟨57, 100⟩, ⟨29, 50⟩, .panel 8 4 exp_B0_57 none none false p57_B0_t_745⟩

theorem entry_B0_57_bounds : entry_B0_57.pL = ⟨57, 100⟩ ∧ entry_B0_57.pU = ⟨29, 50⟩ := ⟨rfl, rfl⟩

theorem entry_B0_57_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_57 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p57_B0_ok_745 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end
