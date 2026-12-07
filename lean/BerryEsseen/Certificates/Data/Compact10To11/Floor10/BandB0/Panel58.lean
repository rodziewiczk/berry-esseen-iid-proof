module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_58 : SInt := ⟨false, 668694472671971246⟩
private def pu_B0_58 : SInt := ⟨false, 680223687718039716⟩
private def mu_B0_58 : SInt := ⟨false, 569034216698087065⟩

@[expose] def exp_B0_58 : DirectPanelExports1011 :=
  { dBoxHi := ⟨7742021, 10000000⟩, alInit := ⟨4791011, 5000000⟩, blInit := ⟨62793, 80000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 5000000⟩, bOutHi := ⟨false, 633143, 10000000⟩,
    hMinusOut := ⟨10872991, 10000000⟩, hPlusOut := ⟨333509, 312500⟩,
    boxQuads := [
      { a := ⟨false, 859459, 2000000⟩, fPlus := ⟨false, 313933, 625000⟩, fMinus := ⟨false, 179483, 400000⟩, qBudget := ⟨2632441, 5000000⟩ },
      { a := ⟨false, 2148727, 5000000⟩, fPlus := ⟨false, 5023259, 10000000⟩, fMinus := ⟨false, 2243669, 5000000⟩, qBudget := ⟨2632641, 5000000⟩ },
      { a := ⟨false, 211387, 625000⟩, fPlus := ⟨false, 5098317, 10000000⟩, fMinus := ⟨false, 2273511, 5000000⟩, qBudget := ⟨2677941, 5000000⟩ }
    ] }

private def p58_B0_t_536 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafEmpty)))))) (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty)))

private theorem p58_B0_ok_536 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_58 pu_B0_58 mu_B0_58 c0_B0 cap_B0 exp_B0_58 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p58_B0_t_536 = true := by
  prawitz_kernel_rfl

private def p58_B0_t_537 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty)))

private theorem p58_B0_ok_537 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_58 pu_B0_58 mu_B0_58 c0_B0 cap_B0 exp_B0_58 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p58_B0_t_537 = true := by
  prawitz_kernel_rfl

private def p58_B0_t_538 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p58_B0_t_536 p58_B0_t_537

private theorem p58_B0_ok_538 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_58 pu_B0_58 mu_B0_58 c0_B0 cap_B0 exp_B0_58 rootBox1011_B0 p58_B0_t_538 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p58_B0_ok_536 p58_B0_ok_537

def entry_B0_58 : DirectPanelEntry1011 :=
  ⟨⟨29, 50⟩, ⟨59, 100⟩, .panel 8 4 exp_B0_58 none none false p58_B0_t_538⟩

theorem entry_B0_58_bounds : entry_B0_58.pL = ⟨29, 50⟩ ∧ entry_B0_58.pU = ⟨59, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_58_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_58 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p58_B0_ok_538 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
