module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandB0.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersB0

private def pl_B0_54 : SInt := ⟨false, 622577612487697367⟩
private def pu_B0_54 : SInt := ⟨false, 634106827533765837⟩
private def mu_B0_54 : SInt := ⟨false, 574613116934318777⟩

@[expose] def exp_B0_54 : DirectPanelExports1011 :=
  { dBoxHi := ⟨6560949, 10000000⟩, alInit := ⟨9292319, 10000000⟩, blInit := ⟨2201693, 2500000⟩, mlInit := ⟨4550009, 10000000⟩,
    rlOut := ⟨1, 1⟩, ruOut := ⟨11000001, 10000000⟩, bOutLo := ⟨true, 633143, 10000000⟩, bOutHi := ⟨false, 474857, 5000000⟩,
    hMinusOut := ⟨7140723, 10000000⟩, hPlusOut := ⟨3557709, 5000000⟩,
    boxQuads := [
      { a := ⟨false, 562701, 1250000⟩, fPlus := ⟨false, 809631, 2500000⟩, fMinus := ⟨false, 2903541, 10000000⟩, qBudget := ⟨282793, 500000⟩ },
      { a := ⟨false, 4501791, 10000000⟩, fPlus := ⟨false, 1619337, 5000000⟩, fMinus := ⟨false, 116149, 400000⟩, qBudget := ⟨282813, 500000⟩ },
      { a := ⟨false, 3459373, 10000000⟩, fPlus := ⟨false, 1632333, 5000000⟩, fMinus := ⟨false, 1472771, 5000000⟩, qBudget := ⟨2860061, 5000000⟩ }
    ] }

private def p54_B0_t_680 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 759771, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

private theorem p54_B0_ok_680 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_680 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_681 : FiniteInitTree4 :=
  (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ .leafEmpty .leafEmpty) .leafEmpty))

private theorem p54_B0_ok_681 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_681 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_682 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk))))))) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)))))))

private theorem p54_B0_ok_682 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_682 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_683 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty))) .leafEmpty))) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 1600⟩ .leafEmpty (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))))) (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 789, 4000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 789, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)))))

private theorem p54_B0_ok_683 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_683 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_684 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 759771, 8000000⟩ .leafEmpty (.split 2 ⟨true, 789, 8000⟩ .leafEmpty .leafEmpty)))) .leafEmpty) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 81, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 81, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)) .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 41, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty)))))

private theorem p54_B0_ok_684 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_684 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_685 : FiniteInitTree4 :=
  (.split 1 ⟨true, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 43, 88⟩ .leafEmpty (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty))) (.split 2 ⟨true, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty))) .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty)))))

private theorem p54_B0_ok_685 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_685 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_686 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p54_B0_t_684 p54_B0_t_685

private theorem p54_B0_ok_686 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_686 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_684 p54_B0_ok_685

private def p54_B0_t_687 : FiniteInitTree4 := .split 2 ⟨true, 263, 2000⟩ p54_B0_t_683 p54_B0_t_686

private theorem p54_B0_ok_687 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_687 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨true, 263, 2000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 2000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_683 p54_B0_ok_686

private def p54_B0_t_688 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p54_B0_t_682 p54_B0_t_687

private theorem p54_B0_ok_688 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_688 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_682 p54_B0_ok_687

private def p54_B0_t_689 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p54_B0_t_681 p54_B0_t_688

private theorem p54_B0_ok_689 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_689 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_681 p54_B0_ok_688

private def p54_B0_t_690 : FiniteInitTree4 := .split 2 ⟨true, 263, 1000⟩ p54_B0_t_680 p54_B0_t_689

private theorem p54_B0_ok_690 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_690 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨true, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 1000⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_680 p54_B0_ok_689

private def p54_B0_t_691 : FiniteInitTree4 :=
  (.split 2 ⟨true, 263, 1000⟩ .leafEmpty (.split 1 ⟨false, 253257, 2000000⟩ (.split 3 ⟨false, 21, 44⟩ (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) .leafEmpty)))) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty))) (.split 2 ⟨true, 263, 2000⟩ .leafEmpty (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨true, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨true, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty) .leafEmpty)) .leafEmpty)))) .leafEmpty))

private theorem p54_B0_ok_691 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_691 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_692 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p54_B0_t_690 p54_B0_t_691

private theorem p54_B0_ok_692 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_692 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_690 p54_B0_ok_691

private def p54_B0_t_693 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_693 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_693 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_694 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafEmpty) .leafEmpty)))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty))))) .leafEmpty))) .leafEmpty)

private theorem p54_B0_ok_694 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_694 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_695 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)) (.split 1 ⟨true, 253257, 4000000⟩ .leafEmpty (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨true, 253257, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))) .leafEmpty))) .leafEmpty)

private theorem p54_B0_ok_695 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_695 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_696 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p54_B0_t_694 p54_B0_t_695

private theorem p54_B0_ok_696 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_696 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_694 p54_B0_ok_695

private def p54_B0_t_697 : FiniteInitTree4 := .split 1 ⟨true, 253257, 2000000⟩ p54_B0_t_693 p54_B0_t_696

private theorem p54_B0_ok_697 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_697 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨true, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_693 p54_B0_ok_696

private def p54_B0_t_698 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_698 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_698 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_699 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p54_B0_t_697 p54_B0_t_698

private theorem p54_B0_ok_699 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_699 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_697 p54_B0_ok_698

private def p54_B0_t_700 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 3 ⟨false, 41, 88⟩ .leafEmpty (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

private theorem p54_B0_ok_700 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_700 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_701 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ .leafEmpty .leafEmpty) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 263, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p54_B0_ok_701 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_701 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_702 : FiniteInitTree4 :=
  (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk))) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)))))

private theorem p54_B0_ok_702 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_702 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_703 : FiniteInitTree4 := .split 2 ⟨false, 263, 4000⟩ p54_B0_t_701 p54_B0_t_702

private theorem p54_B0_ok_703 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_703 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 4000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 263, 4000⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_701 p54_B0_ok_702

private def p54_B0_t_704 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 4000⟩ .leafEmpty (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ .leafEmpty (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) .leafEmpty))

private theorem p54_B0_ok_704 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_704 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_705 : FiniteInitTree4 := .split 1 ⟨false, 253257, 4000000⟩ p54_B0_t_703 p54_B0_t_704

private theorem p54_B0_ok_705 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_705 = true :=
  checkRichExportTree_split (bL := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 4000000⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_703 p54_B0_ok_704

private def p54_B0_t_706 : FiniteInitTree4 := .split 0 ⟨false, 21, 20⟩ p54_B0_t_700 p54_B0_t_705

private theorem p54_B0_ok_706 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_706 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨21, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨21, 20⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_700 p54_B0_ok_705

private def p54_B0_t_707 : FiniteInitTree4 :=
  (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) .leafEmpty)))) .leafEmpty) (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 263, 1600⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 41, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 759771, 8000000⟩ (.split 2 ⟨false, 1841, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty)) .leafEmpty))))

private theorem p54_B0_ok_707 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_707 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_708 : FiniteInitTree4 := .split 2 ⟨false, 263, 2000⟩ p54_B0_t_706 p54_B0_t_707

private theorem p54_B0_ok_708 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ } p54_B0_t_708 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 2000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 263, 2000⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_706 p54_B0_ok_707

private def p54_B0_t_709 : FiniteInitTree4 :=
  (.split 2 ⟨false, 263, 2000⟩ (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 83, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 41, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 263, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 263, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk)) .leafEmpty)) .leafEmpty) (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 17, 16⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty) (.split 1 ⟨false, 253257, 8000000⟩ (.split 2 ⟨false, 789, 8000⟩ (.split 0 ⟨false, 87, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 87, 80⟩ .leafEmpty .leafOk)) .leafEmpty)) .leafEmpty)) .leafEmpty)) (.split 0 ⟨false, 21, 20⟩ (.split 1 ⟨false, 253257, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 253257, 4000000⟩ (.split 2 ⟨false, 789, 4000⟩ (.split 3 ⟨false, 43, 88⟩ (.split 0 ⟨false, 43, 40⟩ .leafEmpty (.split 1 ⟨false, 253257, 8000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty) .leafEmpty)))

private theorem p54_B0_ok_709 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ } p54_B0_t_709 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_710 : FiniteInitTree4 := .split 3 ⟨false, 21, 44⟩ p54_B0_t_708 p54_B0_t_709

private theorem p54_B0_ok_710 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_710 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨21, 44⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨21, 44⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_708 p54_B0_ok_709

private def p54_B0_t_711 : FiniteInitTree4 :=
  .leafEmpty

private theorem p54_B0_ok_711 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_711 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_712 : FiniteInitTree4 := .split 1 ⟨false, 253257, 2000000⟩ p54_B0_t_710 p54_B0_t_711

private theorem p54_B0_ok_712 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_712 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 253257, 2000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_710 p54_B0_ok_711

private def p54_B0_t_713 : FiniteInitTree4 :=
  (.split 1 ⟨false, 253257, 2000000⟩ .leafEmpty .leafEmpty)

private theorem p54_B0_ok_713 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_713 = true := by
  prawitz_kernel_rfl

private def p54_B0_t_714 : FiniteInitTree4 := .split 2 ⟨false, 263, 1000⟩ p54_B0_t_712 p54_B0_t_713

private theorem p54_B0_ok_714 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_714 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 1000⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 263, 1000⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_712 p54_B0_ok_713

private def p54_B0_t_715 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p54_B0_t_699 p54_B0_t_714

private theorem p54_B0_ok_715 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ } p54_B0_t_715 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_699 p54_B0_ok_714

private def p54_B0_t_716 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p54_B0_t_692 p54_B0_t_715

private theorem p54_B0_ok_716 :
    checkRichExportTree 8 11 hc_B0 ki_B0 rfb_B0 negRaysB0 posRaysB0 pl_B0_54 pu_B0_54 mu_B0_54 c0_B0 cap_B0 exp_B0_54 rootBox1011_B0 p54_B0_t_716 = true :=
  checkRichExportTree_split (bL := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨true, 263, 500⟩, gu := ⟨false, 0, 1⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨1, 1⟩, ru := ⟨11, 10⟩, bl := ⟨true, 253257, 1000000⟩, bu := ⟨false, 253257, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 263, 500⟩, ml := ⟨5, 11⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p54_B0_ok_692 p54_B0_ok_715

def entry_B0_54 : DirectPanelEntry1011 :=
  ⟨⟨27, 50⟩, ⟨11, 20⟩, .panel 8 4 exp_B0_54 (some 76) (some 64) false p54_B0_t_716⟩

theorem entry_B0_54_bounds : entry_B0_54.pL = ⟨27, 50⟩ ∧ entry_B0_54.pU = ⟨11, 20⟩ := ⟨rfl, rfl⟩

theorem entry_B0_54_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgB0 verifiedSpecsB0 entry_B0_54 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p54_B0_ok_716 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end
