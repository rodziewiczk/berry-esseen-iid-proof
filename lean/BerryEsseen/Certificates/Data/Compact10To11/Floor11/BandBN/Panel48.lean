module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_48 : SInt := ⟨false, 553402322211286548⟩
private def pu_BN_48 : SInt := ⟨false, 564931537257355019⟩
private def mu_BN_48 : SInt := ⟨false, 576345448621441339⟩

@[expose] def exp_BN_48 : DirectPanelExports1011 :=
  { dBoxHi := ⟨827749, 625000⟩, alInit := ⟨2718197, 5000000⟩, blInit := ⟨173783, 200000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 10000000⟩, bOutHi := ⟨false, 1152079, 5000000⟩,
    hMinusOut := ⟨17214081, 10000000⟩, hPlusOut := ⟨15015117, 10000000⟩,
    boxQuads := [
      { a := ⟨false, 7852677, 10000000⟩, fPlus := ⟨false, 6023063, 10000000⟩, fMinus := ⟨false, 7269451, 10000000⟩, qBudget := ⟨295271, 500000⟩ },
      { a := ⟨false, 7853151, 10000000⟩, fPlus := ⟨false, 3011681, 5000000⟩, fMinus := ⟨false, 3634961, 5000000⟩, qBudget := ⟨295293, 500000⟩ },
      { a := ⟨false, 7257229, 10000000⟩, fPlus := ⟨false, 3032081, 5000000⟩, fMinus := ⟨false, 7334193, 10000000⟩, qBudget := ⟨37287, 62500⟩ }
    ] }

private def p48_BN_t_143 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafEmpty) .leafOk))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p48_BN_ok_143 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_48 pu_BN_48 mu_BN_48 c0_BN cap_BN exp_BN_48 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p48_BN_t_143 = true := by
  prawitz_kernel_rfl

private def p48_BN_t_144 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty)

private theorem p48_BN_ok_144 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_48 pu_BN_48 mu_BN_48 c0_BN cap_BN exp_BN_48 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p48_BN_t_144 = true := by
  prawitz_kernel_rfl

private def p48_BN_t_145 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ .leafOk (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty .leafOk) .leafEmpty)))) (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ .leafOk .leafEmpty) .leafEmpty)))))

private theorem p48_BN_ok_145 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_48 pu_BN_48 mu_BN_48 c0_BN cap_BN exp_BN_48 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p48_BN_t_145 = true := by
  prawitz_kernel_rfl

private def p48_BN_t_146 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p48_BN_t_144 p48_BN_t_145

private theorem p48_BN_ok_146 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_48 pu_BN_48 mu_BN_48 c0_BN cap_BN exp_BN_48 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p48_BN_t_146 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_BN_ok_144 p48_BN_ok_145

private def p48_BN_t_147 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p48_BN_t_143 p48_BN_t_146

private theorem p48_BN_ok_147 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_48 pu_BN_48 mu_BN_48 c0_BN cap_BN exp_BN_48 rootBox1011_BN p48_BN_t_147 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p48_BN_ok_143 p48_BN_ok_146

def entry_BN_48 : DirectPanelEntry1011 :=
  ⟨⟨12, 25⟩, ⟨49, 100⟩, .panel 8 4 exp_BN_48 (some 76) (some 84) false p48_BN_t_147⟩

theorem entry_BN_48_bounds : entry_BN_48.pL = ⟨12, 25⟩ ∧ entry_BN_48.pU = ⟨49, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_48_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_48 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p48_BN_ok_147 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end
