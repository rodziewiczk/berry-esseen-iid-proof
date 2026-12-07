module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_41 : SInt := ⟨false, 472697816888807260⟩
private def pu_B0_41 : SInt := ⟨false, 484227031934875730⟩
private def mu_B0_41 : SInt := ⟨false, 569034216698087065⟩

@[expose] def exp_B0_41 : DirectPanelExports1011 :=
  { dBoxHi := ⟨13380017, 10000000⟩, alInit := ⟨867483, 2000000⟩, blInit := ⟨9149691, 10000000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨false, 0, 1⟩, bOutHi := ⟨false, 2532571, 10000000⟩,
    hMinusOut := ⟨8242973, 5000000⟩, hPlusOut := ⟨615327, 500000⟩,
    boxQuads := [
      { a := ⟨false, 829651, 1000000⟩, fPlus := ⟨false, 172223, 250000⟩, fMinus := ⟨false, 183233, 200000⟩, qBudget := ⟨278621, 1000000⟩ },
      { a := ⟨false, 457723, 500000⟩, fPlus := ⟨false, 172223, 250000⟩, fMinus := ⟨false, 183233, 200000⟩, qBudget := ⟨398183, 1000000⟩ },
      { a := ⟨false, 414981, 500000⟩, fPlus := ⟨false, 688941, 1000000⟩, fMinus := ⟨false, 916487, 1000000⟩, qBudget := ⟨278861, 1000000⟩ },
      { a := ⟨false, 28619, 31250⟩, fPlus := ⟨false, 688941, 1000000⟩, fMinus := ⟨false, 916487, 1000000⟩, qBudget := ⟨398447, 1000000⟩ },
      { a := ⟨false, 375551, 500000⟩, fPlus := ⟨false, 345393, 500000⟩, fMinus := ⟨false, 464319, 500000⟩, qBudget := ⟨287921, 1000000⟩ },
      { a := ⟨false, 414893, 500000⟩, fPlus := ⟨false, 345393, 500000⟩, fMinus := ⟨false, 464319, 500000⟩, qBudget := ⟨408413, 1000000⟩ }
    ] }

private def p41_B0_t_51 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafEmpty))))) .leafEmpty))) (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty))) (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)))

private theorem p41_B0_ok_51 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_51 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_52 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p41_B0_ok_52 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_52 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_53 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))))))

private theorem p41_B0_ok_53 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p41_B0_t_53 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_54 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty)))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) .leafEmpty)))))

private theorem p41_B0_ok_54 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p41_B0_t_54 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_55 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p41_B0_t_53 p41_B0_t_54

private theorem p41_B0_ok_55 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_55 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_53 p41_B0_ok_54

private def p41_B0_t_56 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk))) .leafEmpty))) (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))))

private theorem p41_B0_ok_56 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_56 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_57 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p41_B0_t_55 p41_B0_t_56

private theorem p41_B0_ok_57 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_57 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_55 p41_B0_ok_56

private def p41_B0_t_58 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ .leafOk .leafEmpty))) .leafEmpty))

private theorem p41_B0_ok_58 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_58 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_59 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))))) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)))))))

private theorem p41_B0_ok_59 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p41_B0_t_59 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_60 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)))) .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 1600000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p41_B0_ok_60 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 789, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p41_B0_t_60 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_61 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))))))

private theorem p41_B0_ok_61 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 789, 2000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p41_B0_t_61 = true := by
  prawitz_kernel_rfl

private def p41_B0_t_62 : FiniteInitTree4 := .split 2 ⟨false, 789, 2000⟩ p41_B0_t_60 p41_B0_t_61

private theorem p41_B0_ok_62 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p41_B0_t_62 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 789, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 789, 2000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_60 p41_B0_ok_61

private def p41_B0_t_63 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p41_B0_t_59 p41_B0_t_62

private theorem p41_B0_ok_63 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_63 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_59 p41_B0_ok_62

private def p41_B0_t_64 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p41_B0_t_58 p41_B0_t_63

private theorem p41_B0_ok_64 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_64 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_58 p41_B0_ok_63

private def p41_B0_t_65 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p41_B0_t_57 p41_B0_t_64

private theorem p41_B0_ok_65 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_65 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_57 p41_B0_ok_64

private def p41_B0_t_66 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p41_B0_t_52 p41_B0_t_65

private theorem p41_B0_ok_66 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p41_B0_t_66 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_52 p41_B0_ok_65

private def p41_B0_t_67 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p41_B0_t_51 p41_B0_t_66

private theorem p41_B0_ok_67 :
    checkRichExportTree 8 10 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_41 pu_B0_41 mu_B0_41 c0_B0 cap_B0 exp_B0_41 rootBox1011_B0 p41_B0_t_67 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p41_B0_ok_51 p41_B0_ok_66

def entry_B0_41 : DirectPanelEntry1011 :=
  ⟨⟨41, 100⟩, ⟨21, 50⟩, .panel 8 4 exp_B0_41 (some 68) (some 88) false p41_B0_t_67⟩

theorem entry_B0_41_bounds : entry_B0_41.pL = ⟨41, 100⟩ ∧ entry_B0_41.pU = ⟨21, 50⟩ := ⟨rfl, rfl⟩

theorem entry_B0_41_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgB0 verifiedSpecsB0 entry_B0_41 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p41_B0_ok_67 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
