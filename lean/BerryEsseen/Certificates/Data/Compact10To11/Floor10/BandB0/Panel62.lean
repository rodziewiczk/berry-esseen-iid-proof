module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_62 : SInt := ⟨false, 714811332856245125⟩
private def pu_B0_62 : SInt := ⟨false, 726340547902313595⟩
private def mu_B0_62 : SInt := ⟨false, 559612469309723459⟩

@[expose] def exp_B0_62 : DirectPanelExports1011 :=
  { dBoxHi := ⟨10148179, 10000000⟩, alInit := ⟨4724639, 5000000⟩, blInit := ⟨1139913, 2000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 2532571, 10000000⟩, bOutHi := ⟨false, 0, 1⟩,
    hMinusOut := ⟨96057, 62500⟩, hPlusOut := ⟨1848351, 1000000⟩,
    boxQuads := [
      { a := ⟨false, 1937369, 5000000⟩, fPlus := ⟨false, 8158529, 10000000⟩, fMinus := ⟨false, 1274871, 2000000⟩, qBudget := ⟨4394963, 10000000⟩ },
      { a := ⟨false, 1937423, 5000000⟩, fPlus := ⟨false, 4079573, 5000000⟩, fMinus := ⟨false, 3187351, 5000000⟩, qBudget := ⟨4395363, 10000000⟩ },
      { a := ⟨false, 1496643, 5000000⟩, fPlus := ⟨false, 8299007, 10000000⟩, fMinus := ⟨false, 1290673, 2000000⟩, qBudget := ⟨4485963, 10000000⟩ }
    ] }

private def p62_B0_t_542 : FiniteInitTree4 :=
  (.split 2 ⟨false, 0, 1⟩ (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ .leafOk .leafOk) (.split 3 ⟨false, 21, 44⟩ .leafOk .leafEmpty)) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty))

private theorem p62_B0_ok_542 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_62 pu_B0_62 mu_B0_62 c0_B0 cap_B0 exp_B0_62 rootBox1011_B0 p62_B0_t_542 = true := by
  prawitz_kernel_rfl

def entry_B0_62 : DirectPanelEntry1011 :=
  ⟨⟨31, 50⟩, ⟨63, 100⟩, .panel 8 4 exp_B0_62 none none false p62_B0_t_542⟩

theorem entry_B0_62_bounds : entry_B0_62.pL = ⟨31, 50⟩ ∧ entry_B0_62.pU = ⟨63, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_62_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_62 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p62_B0_ok_542 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
