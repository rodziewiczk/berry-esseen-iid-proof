module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_52 : SInt := ⟨false, 599519182395560427⟩
private def pu_B0_52 : SInt := ⟨false, 611048397441628898⟩
private def mu_B0_52 : SInt := ⟨false, 575999399086418321⟩

@[expose] def exp_B0_52 : DirectPanelExports1011 :=
  { dBoxHi := ⟨310031, 312500⟩, alInit := ⟨1448167, 2000000⟩, blInit := ⟨7993923, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 5000000⟩, bOutHi := ⟨false, 633143, 5000000⟩,
    hMinusOut := ⟨14052989, 10000000⟩, hPlusOut := ⟨1530717, 1250000⟩,
    boxQuads := [
      { a := ⟨false, 660973, 1250000⟩, fPlus := ⟨false, 2506403, 5000000⟩, fMinus := ⟨false, 1121051, 2000000⟩, qBudget := ⟨1050949, 2000000⟩ },
      { a := ⟨false, 1057607, 2000000⟩, fPlus := ⟨false, 5013139, 10000000⟩, fMinus := ⟨false, 560559, 1000000⟩, qBudget := ⟨1051029, 2000000⟩ },
      { a := ⟨false, 4393439, 10000000⟩, fPlus := ⟨false, 1272149, 2500000⟩, fMinus := ⟨false, 5681669, 10000000⟩, qBudget := ⟨1069149, 2000000⟩ }
    ] }

private def p52_B0_t_308 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafOk .leafOk)))))) (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty))) (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

private theorem p52_B0_ok_308 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_308 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_309 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafOk)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty)))

private theorem p52_B0_ok_309 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p52_B0_t_309 = true := by
  prawitz_kernel_rfl

private def p52_B0_t_310 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p52_B0_t_308 p52_B0_t_309

private theorem p52_B0_ok_310 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_52 pu_B0_52 mu_B0_52 c0_B0 cap_B0 exp_B0_52 rootBox1011_B0 p52_B0_t_310 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p52_B0_ok_308 p52_B0_ok_309

def entry_B0_52 : DirectPanelEntry1011 :=
  ⟨⟨13, 25⟩, ⟨53, 100⟩, .panel 8 4 exp_B0_52 (some 76) (some 72) false p52_B0_t_310⟩

theorem entry_B0_52_bounds : entry_B0_52.pL = ⟨13, 25⟩ ∧ entry_B0_52.pU = ⟨53, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_52_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_52 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p52_B0_ok_310 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
