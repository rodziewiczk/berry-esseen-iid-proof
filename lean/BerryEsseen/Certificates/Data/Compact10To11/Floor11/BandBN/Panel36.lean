module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_36 : SInt := ⟨false, 415051741658464911⟩
private def pu_BN_36 : SInt := ⟨false, 426580956704533382⟩
private def mu_BN_36 : SInt := ⟨false, 556635469420934307⟩

@[expose] def exp_BN_36 : DirectPanelExports1011 :=
  { dBoxHi := ⟨7718851, 5000000⟩, alInit := ⟨361301, 1000000⟩, blInit := ⟨1166159, 1250000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨false, 0, 1⟩, bOutHi := ⟨false, 3072211, 10000000⟩,
    hMinusOut := ⟨3749567, 2000000⟩, hPlusOut := ⟨13273809, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 543923, 500000⟩, fPlus := ⟨false, 202407, 250000⟩, fMinus := ⟨false, 623537, 500000⟩, qBudget := ⟨356147, 1000000⟩ },
      { a := ⟨false, 1141483, 1000000⟩, fPlus := ⟨false, 202407, 250000⟩, fMinus := ⟨false, 623537, 500000⟩, qBudget := ⟨207821, 500000⟩ },
      { a := ⟨false, 272073, 250000⟩, fPlus := ⟨false, 404831, 500000⟩, fMinus := ⟨false, 49903, 40000⟩, qBudget := ⟨356411, 1000000⟩ },
      { a := ⟨false, 1141961, 1000000⟩, fPlus := ⟨false, 404831, 500000⟩, fMinus := ⟨false, 49903, 40000⟩, qBudget := ⟨207959, 500000⟩ },
      { a := ⟨false, 16131, 15625⟩, fPlus := ⟨false, 81043, 100000⟩, fMinus := ⟨false, 1258969, 1000000⟩, qBudget := ⟨362417, 1000000⟩ },
      { a := ⟨false, 216753, 200000⟩, fPlus := ⟨false, 81043, 100000⟩, fMinus := ⟨false, 1258969, 1000000⟩, qBudget := ⟨422197, 1000000⟩ }
    ] }

private def p36_BN_t_23 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ .leafEmpty .leafEmpty)

private theorem p36_BN_ok_23 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_36 pu_BN_36 mu_BN_36 c0_BN cap_BN exp_BN_36 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p36_BN_t_23 = true := by
  prawitz_kernel_rfl

private def p36_BN_t_24 : FiniteInitTree4 :=
  .leafEmpty

private theorem p36_BN_ok_24 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_36 pu_BN_36 mu_BN_36 c0_BN cap_BN exp_BN_36 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p36_BN_t_24 = true := by
  prawitz_kernel_rfl

private def p36_BN_t_25 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))) .leafEmpty) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p36_BN_ok_25 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_36 pu_BN_36 mu_BN_36 c0_BN cap_BN exp_BN_36 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p36_BN_t_25 = true := by
  prawitz_kernel_rfl

private def p36_BN_t_26 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty)) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))) (.split 1 ⟨false, 921663, 4000000⟩ .leafOk (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))))))

private theorem p36_BN_ok_26 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_36 pu_BN_36 mu_BN_36 c0_BN cap_BN exp_BN_36 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p36_BN_t_26 = true := by
  prawitz_kernel_rfl

private def p36_BN_t_27 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p36_BN_t_25 p36_BN_t_26

private theorem p36_BN_ok_27 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_36 pu_BN_36 mu_BN_36 c0_BN cap_BN exp_BN_36 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p36_BN_t_27 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p36_BN_ok_25 p36_BN_ok_26

private def p36_BN_t_28 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p36_BN_t_24 p36_BN_t_27

private theorem p36_BN_ok_28 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_36 pu_BN_36 mu_BN_36 c0_BN cap_BN exp_BN_36 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p36_BN_t_28 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p36_BN_ok_24 p36_BN_ok_27

private def p36_BN_t_29 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p36_BN_t_23 p36_BN_t_28

private theorem p36_BN_ok_29 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_36 pu_BN_36 mu_BN_36 c0_BN cap_BN exp_BN_36 rootBox1011_BN p36_BN_t_29 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p36_BN_ok_23 p36_BN_ok_28

def entry_BN_36 : DirectPanelEntry1011 :=
  ⟨⟨9, 25⟩, ⟨37, 100⟩, .panel 8 4 exp_BN_36 (some 68) none false p36_BN_t_29⟩

theorem entry_BN_36_bounds : entry_BN_36.pL = ⟨9, 25⟩ ∧ entry_BN_36.pU = ⟨37, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_36_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_36 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p36_BN_ok_29 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end
