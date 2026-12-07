module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_55 : SInt := ⟨false, 634106827533765836⟩
private def pu_B0_55 : SInt := ⟨false, 645636042579834307⟩
private def mu_B0_55 : SInt := ⟨false, 573571206526937404⟩

@[expose] def exp_B0_55 : DirectPanelExports1011 :=
  { dBoxHi := ⟨6799711, 10000000⟩, alInit := ⟨467079, 500000⟩, blInit := ⟨2153831, 2500000⟩, mlInit := ⟨2272727, 5000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 10000000⟩, bOutHi := ⟨false, 474857, 5000000⟩,
    hMinusOut := ⟨2167003, 2500000⟩, hPlusOut := ⟨2073083, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 4548091, 10000000⟩, fPlus := ⟨false, 1769569, 5000000⟩, fMinus := ⟨false, 1642859, 5000000⟩, qBudget := ⟨5629807, 10000000⟩ },
      { a := ⟨false, 2274139, 5000000⟩, fPlus := ⟨false, 1769657, 5000000⟩, fMinus := ⟨false, 328593, 1000000⟩, qBudget := ⟨5630207, 10000000⟩ },
      { a := ⟨false, 351923, 1000000⟩, fPlus := ⟨false, 3579157, 10000000⟩, fMinus := ⟨false, 833479, 2500000⟩, qBudget := ⟨5717023, 10000000⟩ }
    ] }

private def p55_B0_t_717 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem p55_B0_ok_717 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_717 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_718 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem p55_B0_ok_718 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_718 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_719 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafOk))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))))))

private theorem p55_B0_ok_719 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p55_B0_t_719 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_720 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem p55_B0_ok_720 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p55_B0_t_720 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_721 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty))) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))))

private theorem p55_B0_ok_721 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p55_B0_t_721 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_722 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p55_B0_t_720 p55_B0_t_721

private theorem p55_B0_ok_722 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p55_B0_t_722 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_B0_ok_720 p55_B0_ok_721

private def p55_B0_t_723 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p55_B0_t_719 p55_B0_t_722

private theorem p55_B0_ok_723 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_723 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_B0_ok_719 p55_B0_ok_722

private def p55_B0_t_724 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p55_B0_t_718 p55_B0_t_723

private theorem p55_B0_ok_724 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_724 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_B0_ok_718 p55_B0_ok_723

private def p55_B0_t_725 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p55_B0_t_717 p55_B0_t_724

private theorem p55_B0_ok_725 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_725 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_B0_ok_717 p55_B0_ok_724

private def p55_B0_t_726 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty)))) .leafEmpty))) .leafEmpty) .leafEmpty))

private theorem p55_B0_ok_726 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_726 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_727 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p55_B0_t_725 p55_B0_t_726

private theorem p55_B0_ok_727 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_727 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_B0_ok_725 p55_B0_ok_726

private def p55_B0_t_728 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨true, 253257, 2000000⟩ .leafEmpty (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty))) .leafEmpty))) .leafEmpty)

private theorem p55_B0_ok_728 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_728 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_729 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 1000⟩ (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk))) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 253257, 8000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty)))) (.split 0 ⟨false, 21, 20⟩ .leafEmpty (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))))) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty))

private theorem p55_B0_ok_729 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_729 = true := by
  prawitz_kernel_rfl

private def p55_B0_t_730 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p55_B0_t_728 p55_B0_t_729

private theorem p55_B0_ok_730 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p55_B0_t_730 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_B0_ok_728 p55_B0_ok_729

private def p55_B0_t_731 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p55_B0_t_727 p55_B0_t_730

private theorem p55_B0_ok_731 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_55 pu_B0_55 mu_B0_55 c0_B0 cap_B0 exp_B0_55 rootBox1011_B0 p55_B0_t_731 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p55_B0_ok_727 p55_B0_ok_730

def entry_B0_55 : DirectPanelEntry1011 :=
  ⟨⟨11, 20⟩, ⟨14, 25⟩, .panel 8 4 exp_B0_55 none none false p55_B0_t_731⟩

theorem entry_B0_55_bounds : entry_B0_55.pL = ⟨11, 20⟩ ∧ entry_B0_55.pU = ⟨14, 25⟩ := ⟨rfl, rfl⟩

theorem entry_B0_55_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_55 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p55_B0_ok_731 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end
