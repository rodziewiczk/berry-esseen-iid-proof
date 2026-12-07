module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_59 : SInt := ⟨false, 680223687718039715⟩
private def pu_B0_59 : SInt := ⟨false, 691752902764108186⟩
private def mu_B0_59 : SInt := ⟨false, 567045194125098949⟩

@[expose] def exp_B0_59 : DirectPanelExports1011 :=
  { dBoxHi := ⟨1709861, 2500000⟩, alInit := ⟨5358627, 5000000⟩, blInit := ⟨3916043, 5000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 5000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨3787681, 5000000⟩, hPlusOut := ⟨1904753, 2000000⟩,
    boxQuads := [
      { a := ⟨false, 3445749, 10000000⟩, fPlus := ⟨false, 5016749, 10000000⟩, fMinus := ⟨false, 11849, 31250⟩, qBudget := ⟨527461, 1000000⟩ },
      { a := ⟨false, 137833, 400000⟩, fPlus := ⟨false, 5017013, 10000000⟩, fMinus := ⟨false, 3791869, 10000000⟩, qBudget := ⟨527501, 1000000⟩ },
      { a := ⟨false, 2511731, 10000000⟩, fPlus := ⟨false, 634587, 1250000⟩, fMinus := ⟨false, 1917383, 5000000⟩, qBudget := ⟨536561, 1000000⟩ }
    ] }

private def p59_B0_t_539 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)))) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty)))))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p59_B0_ok_539 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_59 pu_B0_59 mu_B0_59 c0_B0 cap_B0 exp_B0_59 rootBox1011_B0 p59_B0_t_539 = true := by
  prawitz_kernel_rfl

def entry_B0_59 : DirectPanelEntry1011 :=
  ⟨⟨59, 100⟩, ⟨3, 5⟩, .panel 8 4 exp_B0_59 none none false p59_B0_t_539⟩

theorem entry_B0_59_bounds : entry_B0_59.pL = ⟨59, 100⟩ ∧ entry_B0_59.pU = ⟨3, 5⟩ := ⟨rfl, rfl⟩

theorem entry_B0_59_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_59 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p59_B0_ok_539 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
