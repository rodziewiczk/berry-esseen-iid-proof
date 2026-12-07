module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_38 : SInt := ⟨false, 438110171750601850⟩
private def pu_B0_38 : SInt := ⟨false, 449639386796670321⟩
private def mu_B0_38 : SInt := ⟨false, 562337390004640798⟩

@[expose] def exp_B0_38 : DirectPanelExports1011 :=
  { dBoxHi := ⟨11984523, 10000000⟩, alInit := ⟨180107, 400000⟩, blInit := ⟨9718309, 10000000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨10499999, 10000000⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨false, 316571, 10000000⟩, bOutHi := ⟨false, 2532571, 10000000⟩,
    hMinusOut := ⟨16120473, 10000000⟩, hPlusOut := ⟨2989813, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 833991, 1000000⟩, fPlus := ⟨false, 45389, 100000⟩, fMinus := ⟨false, 79891, 100000⟩, qBudget := ⟨374169, 1000000⟩ },
      { a := ⟨false, 881229, 1000000⟩, fPlus := ⟨false, 45389, 100000⟩, fMinus := ⟨false, 79891, 100000⟩, qBudget := ⟨439261, 1000000⟩ },
      { a := ⟨false, 208577, 250000⟩, fPlus := ⟨false, 45383, 100000⟩, fMinus := ⟨false, 199801, 250000⟩, qBudget := ⟨18721, 50000⟩ },
      { a := ⟨false, 440787, 500000⟩, fPlus := ⟨false, 45383, 100000⟩, fMinus := ⟨false, 199801, 250000⟩, qBudget := ⟨17581, 40000⟩ },
      { a := ⟨false, 742051, 1000000⟩, fPlus := ⟨false, 451541, 1000000⟩, fMinus := ⟨false, 810311, 1000000⟩, qBudget := ⟨76779, 200000⟩ },
      { a := ⟨false, 784961, 1000000⟩, fPlus := ⟨false, 451541, 1000000⟩, fMinus := ⟨false, 810311, 1000000⟩, qBudget := ⟨449491, 1000000⟩ }
    ] }

private def p38_B0_t_12 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty)

private theorem p38_B0_ok_12 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_12 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_13 : FiniteInitTree4 :=
  .leafEmpty

private theorem p38_B0_ok_13 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_13 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_14 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) .leafEmpty)) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafOk))))))) .leafEmpty) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafOk (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafOk))) .leafEmpty))) (.split 2 ⟨false, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty)))))

private theorem p38_B0_ok_14 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_14 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_15 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty))) .leafEmpty) .leafEmpty)

private theorem p38_B0_ok_15 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_15 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_16 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 41, 88⟩ .leafOk .leafOk) (.split 3 ⟨false, 41, 88⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)))))) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)))))))

private theorem p38_B0_ok_16 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p38_B0_t_16 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_17 : FiniteInitTree4 :=
  (.split 2 ⟨false, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ (.split 2 ⟨false, 263, 800⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafOk (.split 1 ⟨false, 253257, 1600000⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 2 ⟨false, 263, 800⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty)))) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 759771, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 759771, 4000000⟩ .leafOk (.split 2 ⟨false, 1841, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 1772799, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 1772799, 8000000⟩ .leafOk .leafOk)) .leafEmpty)))))

private theorem p38_B0_ok_17 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p38_B0_t_17 = true := by
  prawitz_kernel_rfl

private def p38_B0_t_18 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p38_B0_t_16 p38_B0_t_17

private theorem p38_B0_ok_18 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_18 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_16 p38_B0_ok_17

private def p38_B0_t_19 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p38_B0_t_15 p38_B0_t_18

private theorem p38_B0_ok_19 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_19 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_15 p38_B0_ok_18

private def p38_B0_t_20 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p38_B0_t_14 p38_B0_t_19

private theorem p38_B0_ok_20 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_20 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_14 p38_B0_ok_19

private def p38_B0_t_21 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p38_B0_t_13 p38_B0_t_20

private theorem p38_B0_ok_21 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p38_B0_t_21 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_13 p38_B0_ok_20

private def p38_B0_t_22 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p38_B0_t_12 p38_B0_t_21

private theorem p38_B0_ok_22 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_38 pu_B0_38 mu_B0_38 c0_B0 cap_B0 exp_B0_38 rootBox1011_B0 p38_B0_t_22 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p38_B0_ok_12 p38_B0_ok_21

def entry_B0_38 : DirectPanelEntry1011 :=
  ⟨⟨19, 50⟩, ⟨39, 100⟩, .panel 8 4 exp_B0_38 (some 64) (some 88) false p38_B0_t_22⟩

theorem entry_B0_38_bounds : entry_B0_38.pL = ⟨19, 50⟩ ∧ entry_B0_38.pU = ⟨39, 100⟩ := ⟨rfl, rfl⟩

theorem entry_B0_38_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_38 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p38_B0_ok_22 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end
