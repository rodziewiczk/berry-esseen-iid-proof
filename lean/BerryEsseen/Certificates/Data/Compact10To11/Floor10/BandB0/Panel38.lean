module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_38 : SInt := ⟨false, 438110171750601850⟩
private def pu_B0_38 : SInt := ⟨false, 449639386796670321⟩
private def mu_B0_38 : SInt := ⟨false, 562337390004640798⟩

@[expose] def exp_B0_38 : DirectPanelExports1011 :=
  { dBoxHi := ⟨6711971, 5000000⟩, alInit := ⟨4115733, 10000000⟩, blInit := ⟨9382279, 10000000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨10499999, 10000000⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨false, 316571, 10000000⟩, bOutHi := ⟨false, 2532571, 10000000⟩,
    hMinusOut := ⟨16557213, 10000000⟩, hPlusOut := ⟨6160249, 5000000⟩,
    boxQuads := [
      { a := ⟨false, 26043, 31250⟩, fPlus := ⟨false, 152857, 250000⟩, fMinus := ⟨false, 960219, 1000000⟩, qBudget := ⟨297073, 1000000⟩ },
      { a := ⟨false, 912251, 1000000⟩, fPlus := ⟨false, 152857, 250000⟩, fMinus := ⟨false, 960219, 1000000⟩, qBudget := ⟨49323, 125000⟩ },
      { a := ⟨false, 833689, 1000000⟩, fPlus := ⟨false, 305709, 500000⟩, fMinus := ⟨false, 960579, 1000000⟩, qBudget := ⟨297317, 1000000⟩ },
      { a := ⟨false, 912611, 1000000⟩, fPlus := ⟨false, 305709, 500000⟩, fMinus := ⟨false, 960579, 1000000⟩, qBudget := ⟨12339, 31250⟩ },
      { a := ⟨false, 188311, 250000⟩, fPlus := ⟨false, 611053, 1000000⟩, fMinus := ⟨false, 97417, 100000⟩, qBudget := ⟨19159, 62500⟩ },
      { a := ⟨false, 413259, 500000⟩, fPlus := ⟨false, 611053, 1000000⟩, fMinus := ⟨false, 97417, 100000⟩, qBudget := ⟨202407, 500000⟩ }
    ] }

private def p38_B0_t_12 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty)

private theorem p38_B0_ok_12 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_12 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_13 : FiniteInitTree4 :=
  .leafEmpty

private theorem p38_B0_ok_13 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_13 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) .leafEmpty)) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafOk))))))) .leafEmpty) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty)))))

private theorem p38_B0_ok_14 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_14 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_15 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty))) .leafEmpty) .leafEmpty)

private theorem p38_B0_ok_15 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_15 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_16 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ .leafOk .leafOk) (.split 3 ⟨false, 41, 88⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))))) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk))))))) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ .leafOk .leafEmpty)) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty)))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)) .leafEmpty))))))

private theorem p38_B0_ok_16 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_16 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_17 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p38_B0_t_15 p38_B0_t_16

private theorem p38_B0_ok_17 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_17 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_15 p38_B0_ok_16

private def p38_B0_t_18 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p38_B0_t_14 p38_B0_t_17

private theorem p38_B0_ok_18 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_18 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_14 p38_B0_ok_17

private def p38_B0_t_19 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p38_B0_t_13 p38_B0_t_18

private theorem p38_B0_ok_19 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_19 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_13 p38_B0_ok_18

private def p38_B0_t_20 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p38_B0_t_12 p38_B0_t_19

private theorem p38_B0_ok_20 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 rootBox1011_B0 p38_B0_t_20 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_12 p38_B0_ok_19

def entry_B0_38 : DirectPanelEntry1011 :=
  ⟨⟨19, 50⟩, ⟨39, 100⟩, .panel 8 4 exp_B0_38 (some 64) (some 88) false p38_B0_t_20⟩

theorem entry_B0_38_bounds : entry_B0_38.pL = ⟨19, 50⟩ ∧ entry_B0_38.pU = ⟨39, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_38_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_38 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p38_B0_ok_20 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
