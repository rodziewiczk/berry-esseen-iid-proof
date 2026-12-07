module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor11.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor11

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_53 : SInt := ⟨false, 611048397441628897⟩
private def pu_BN_53 : SInt := ⟨false, 622577612487697368⟩
private def mu_BN_53 : SInt := ⟨false, 575422187398107326⟩

@[expose] def exp_BN_53 : DirectPanelExports1011 :=
  { dBoxHi := ⟨2518933, 2000000⟩, alInit := ⟨388463, 625000⟩, blInit := ⟨2074073, 2500000⟩, mlInit := ⟨2173913, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨true, 768053, 5000000⟩, bOutHi := ⟨false, 1152079, 5000000⟩,
    hMinusOut := ⟨7843383, 5000000⟩, hPlusOut := ⟨3081537, 2500000⟩,
    boxQuads := [
      { a := ⟨false, 7663017, 10000000⟩, fPlus := ⟨false, 5781119, 10000000⟩, fMinus := ⟨false, 6533561, 10000000⟩, qBudget := ⟨5968219, 10000000⟩ },
      { a := ⟨false, 3831737, 5000000⟩, fPlus := ⟨false, 5781411, 10000000⟩, fMinus := ⟨false, 6534007, 10000000⟩, qBudget := ⟨5968659, 10000000⟩ },
      { a := ⟨false, 3532599, 5000000⟩, fPlus := ⟨false, 5821387, 10000000⟩, fMinus := ⟨false, 1318957, 2000000⟩, qBudget := ⟨6028719, 10000000⟩ }
    ] }

private def p53_BN_t_160 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty) (.split 2 ⟨true, 39, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk))) (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) (.split 2 ⟨true, 13, 160⟩ .leafOk .leafOk)))))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty)))

private theorem p53_BN_ok_160 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_160 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_161 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 160⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 39, 160⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ .leafOk .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 4000000⟩ .leafEmpty .leafEmpty)) .leafEmpty))))

private theorem p53_BN_ok_161 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p53_BN_t_161 = true := by
  prawitz_kernel_rfl

private def p53_BN_t_162 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p53_BN_t_160 p53_BN_t_161

private theorem p53_BN_ok_162 :
    checkRichExportTree 8 11 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_53 pu_BN_53 mu_BN_53 c0_BN cap_BN exp_BN_53 rootBox1011_BN p53_BN_t_162 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p53_BN_ok_160 p53_BN_ok_161

def entry_BN_53 : DirectPanelEntry1011 :=
  ⟨⟨53, 100⟩, ⟨27, 50⟩, .panel 8 4 exp_BN_53 (some 80) (some 72) false p53_BN_t_162⟩

theorem entry_BN_53_bounds : entry_BN_53.pL = ⟨53, 100⟩ ∧ entry_BN_53.pU = ⟨27, 50⟩ := ⟨rfl, rfl⟩

theorem entry_BN_53_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor11.suppTbl cfgBN verifiedSpecsBN entry_BN_53 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p53_BN_ok_162 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor11

end
