module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_40 : SInt := ⟨false, 461168601842738790⟩
private def pu_BN_40 : SInt := ⟨false, 472697816888807261⟩
private def mu_BN_40 : SInt := ⟨false, 567045194125098949⟩

@[expose] def exp_BN_40 : DirectPanelExports1011 :=
  { dBoxHi := ⟨7555219, 5000000⟩, alInit := ⟨205093, 500000⟩, blInit := ⟨2384823, 2500000⟩, mlInit := ⟨4362253, 10000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨false, 0, 1⟩, bOutHi := ⟨false, 2880197, 10000000⟩,
    hMinusOut := ⟨15993373, 10000000⟩, hPlusOut := ⟨1449099, 1250000⟩,
    boxQuads := [
      { a := ⟨false, 8697567, 10000000⟩, fPlus := ⟨false, 4364813, 10000000⟩, fMinus := ⟨false, 3045403, 5000000⟩, qBudget := ⟨5867239, 10000000⟩ },
      { a := ⟨false, 8698119, 10000000⟩, fPlus := ⟨false, 2182499, 5000000⟩, fMinus := ⟨false, 6091227, 10000000⟩, qBudget := ⟨5867679, 10000000⟩ },
      { a := ⟨false, 4076177, 5000000⟩, fPlus := ⟨false, 439027, 1000000⟩, fMinus := ⟨false, 768583, 1250000⟩, qBudget := ⟨5927739, 10000000⟩ }
    ] }

private def p40_BN_t_119 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)))) .leafEmpty))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p40_BN_ok_119 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_119 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_120 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty) (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p40_BN_ok_120 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_120 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_121 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 2 ⟨false, 13, 320⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk))))))

private theorem p40_BN_ok_121 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_121 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_122 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk))))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))))

private theorem p40_BN_ok_122 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_122 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_123 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk))))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk))) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))))

private theorem p40_BN_ok_123 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_123 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_124 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ p40_BN_t_122 p40_BN_t_123

private theorem p40_BN_ok_124 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_124 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_122 p40_BN_ok_123

private def p40_BN_t_125 : FiniteInitTree4 := .split 2 ⟨false, 13, 160⟩ p40_BN_t_121 p40_BN_t_124

private theorem p40_BN_ok_125 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_125 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_121 p40_BN_ok_124

private def p40_BN_t_126 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty))))

private theorem p40_BN_ok_126 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_126 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_127 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p40_BN_t_125 p40_BN_t_126

private theorem p40_BN_ok_127 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_127 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_125 p40_BN_ok_126

private def p40_BN_t_128 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) .leafOk))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk))) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk))))) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)))))) .leafEmpty)

private theorem p40_BN_ok_128 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_128 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_129 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 64⟩ .leafEmpty .leafOk)))

private theorem p40_BN_ok_129 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_129 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_130 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 13, 64⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) .leafEmpty)))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))))

private theorem p40_BN_ok_130 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_130 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_131 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ p40_BN_t_129 p40_BN_t_130

private theorem p40_BN_ok_131 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_131 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_129 p40_BN_ok_130

private def p40_BN_t_132 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) .leafOk) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))))

private theorem p40_BN_ok_132 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_132 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_133 : FiniteInitTree4 :=
  (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk))) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk))))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) .leafOk) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))))

private theorem p40_BN_ok_133 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_133 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_134 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ p40_BN_t_132 p40_BN_t_133

private theorem p40_BN_ok_134 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_134 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_132 p40_BN_ok_133

private def p40_BN_t_135 : FiniteInitTree4 := .split 2 ⟨false, 39, 160⟩ p40_BN_t_131 p40_BN_t_134

private theorem p40_BN_ok_135 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_135 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_131 p40_BN_ok_134

private def p40_BN_t_136 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p40_BN_t_128 p40_BN_t_135

private theorem p40_BN_ok_136 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_136 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_128 p40_BN_ok_135

private def p40_BN_t_137 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p40_BN_t_127 p40_BN_t_136

private theorem p40_BN_ok_137 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_137 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_127 p40_BN_ok_136

private def p40_BN_t_138 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨false, 13, 160⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 39, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafEmpty)))))

private theorem p40_BN_ok_138 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_138 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_139 : FiniteInitTree4 :=
  .leafEmpty

private theorem p40_BN_ok_139 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_139 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_140 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk))))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty))))))

private theorem p40_BN_ok_140 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_140 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_141 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty))))

private theorem p40_BN_ok_141 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_141 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_142 : FiniteInitTree4 := .split 2 ⟨false, 39, 160⟩ p40_BN_t_140 p40_BN_t_141

private theorem p40_BN_ok_142 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_142 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_140 p40_BN_ok_141

private def p40_BN_t_143 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p40_BN_t_139 p40_BN_t_142

private theorem p40_BN_ok_143 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_143 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_139 p40_BN_ok_142

private def p40_BN_t_144 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p40_BN_t_138 p40_BN_t_143

private theorem p40_BN_ok_144 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_144 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_138 p40_BN_ok_143

private def p40_BN_t_145 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p40_BN_t_137 p40_BN_t_144

private theorem p40_BN_ok_145 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_145 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_137 p40_BN_ok_144

private def p40_BN_t_146 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk) .leafEmpty)))) .leafEmpty))

private theorem p40_BN_ok_146 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_146 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_147 : FiniteInitTree4 :=
  .leafEmpty

private theorem p40_BN_ok_147 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_147 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_148 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk)))) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty))))

private theorem p40_BN_ok_148 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_148 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_149 : FiniteInitTree4 :=
  .leafEmpty

private theorem p40_BN_ok_149 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_149 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_150 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ p40_BN_t_148 p40_BN_t_149

private theorem p40_BN_ok_150 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_150 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_148 p40_BN_ok_149

private def p40_BN_t_151 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p40_BN_t_147 p40_BN_t_150

private theorem p40_BN_ok_151 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_151 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_147 p40_BN_ok_150

private def p40_BN_t_152 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p40_BN_t_146 p40_BN_t_151

private theorem p40_BN_ok_152 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_152 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_146 p40_BN_ok_151

private def p40_BN_t_153 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p40_BN_t_145 p40_BN_t_152

private theorem p40_BN_ok_153 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_153 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_145 p40_BN_ok_152

private def p40_BN_t_154 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 3 ⟨false, 163, 368⟩ .leafOk .leafOk))) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) .leafOk)))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty .leafOk) .leafEmpty)) .leafEmpty)) .leafEmpty))

private theorem p40_BN_ok_154 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_154 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_155 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 117, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 117, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p40_BN_ok_155 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_155 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_156 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)) .leafOk) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk))))))

private theorem p40_BN_ok_156 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_156 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_157 : FiniteInitTree4 := .split 2 ⟨false, 13, 32⟩ p40_BN_t_155 p40_BN_t_156

private theorem p40_BN_ok_157 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_157 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_155 p40_BN_ok_156

private def p40_BN_t_158 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty))))

private theorem p40_BN_ok_158 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_158 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_159 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ p40_BN_t_157 p40_BN_t_158

private theorem p40_BN_ok_159 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_159 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_157 p40_BN_ok_158

private def p40_BN_t_160 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ .leafOk .leafEmpty)))) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 169, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk))) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk) (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 169, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk)))) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ (.split 3 ⟨false, 169, 368⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty))))))))

private theorem p40_BN_ok_160 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_160 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_161 : FiniteInitTree4 := .split 2 ⟨false, 39, 80⟩ p40_BN_t_159 p40_BN_t_160

private theorem p40_BN_ok_161 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p40_BN_t_161 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_159 p40_BN_ok_160

private def p40_BN_t_162 : FiniteInitTree4 :=
  (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 117, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)))))

private theorem p40_BN_ok_162 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_162 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_163 : FiniteInitTree4 :=
  (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty)))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty))

private theorem p40_BN_ok_163 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_163 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_164 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ p40_BN_t_162 p40_BN_t_163

private theorem p40_BN_ok_164 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_164 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_162 p40_BN_ok_163

private def p40_BN_t_165 : FiniteInitTree4 :=
  (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk))) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk))))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty))))))

private theorem p40_BN_ok_165 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_165 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_166 : FiniteInitTree4 :=
  (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk))) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk))))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 3379431, 16000000⟩ (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 181, 368⟩ .leafOk .leafEmpty))))))

private theorem p40_BN_ok_166 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_166 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_167 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ p40_BN_t_165 p40_BN_t_166

private theorem p40_BN_ok_167 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_167 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_165 p40_BN_ok_166

private def p40_BN_t_168 : FiniteInitTree4 := .split 2 ⟨false, 13, 32⟩ p40_BN_t_164 p40_BN_t_167

private theorem p40_BN_ok_168 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_168 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_164 p40_BN_ok_167

private def p40_BN_t_169 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty))) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty) .leafEmpty))) .leafEmpty) .leafEmpty)))

private theorem p40_BN_ok_169 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_169 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_170 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ p40_BN_t_168 p40_BN_t_169

private theorem p40_BN_ok_170 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_170 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_168 p40_BN_ok_169

private def p40_BN_t_171 : FiniteInitTree4 :=
  (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ .leafEmpty .leafOk)))))) .leafEmpty)

private theorem p40_BN_ok_171 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_171 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_172 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty)))) .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 3993873, 16000000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafOk) (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty)))) (.split 2 ⟨false, 169, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty) .leafEmpty)))) .leafEmpty))

private theorem p40_BN_ok_172 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 91, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_172 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_173 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ (.split 3 ⟨false, 175, 368⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))) .leafEmpty))

private theorem p40_BN_ok_173 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 91, 160⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_173 = true := by
  prawitz_kernel_rfl

private def p40_BN_t_174 : FiniteInitTree4 := .split 2 ⟨false, 91, 160⟩ p40_BN_t_172 p40_BN_t_173

private theorem p40_BN_ok_174 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_174 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 91, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 91, 160⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_172 p40_BN_ok_173

private def p40_BN_t_175 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ p40_BN_t_171 p40_BN_t_174

private theorem p40_BN_ok_175 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_175 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_171 p40_BN_ok_174

private def p40_BN_t_176 : FiniteInitTree4 := .split 2 ⟨false, 39, 80⟩ p40_BN_t_170 p40_BN_t_175

private theorem p40_BN_ok_176 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p40_BN_t_176 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_170 p40_BN_ok_175

private def p40_BN_t_177 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p40_BN_t_161 p40_BN_t_176

private theorem p40_BN_ok_177 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_177 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_161 p40_BN_ok_176

private def p40_BN_t_178 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p40_BN_t_154 p40_BN_t_177

private theorem p40_BN_ok_178 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_178 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_154 p40_BN_ok_177

private def p40_BN_t_179 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p40_BN_t_153 p40_BN_t_178

private theorem p40_BN_ok_179 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_179 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_153 p40_BN_ok_178

private def p40_BN_t_180 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p40_BN_t_120 p40_BN_t_179

private theorem p40_BN_ok_180 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p40_BN_t_180 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_120 p40_BN_ok_179

private def p40_BN_t_181 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p40_BN_t_119 p40_BN_t_180

private theorem p40_BN_ok_181 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_40 pu_BN_40 mu_BN_40 c0_BN cap_BN exp_BN_40 rootBox1011_BN p40_BN_t_181 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p40_BN_ok_119 p40_BN_ok_180

def entry_BN_40 : DirectPanelEntry1011 :=
  ⟨⟨2, 5⟩, ⟨41, 100⟩, .panel 8 4 exp_BN_40 (some 72) (some 92) false p40_BN_t_181⟩

theorem entry_BN_40_bounds : entry_BN_40.pL = ⟨2, 5⟩ ∧ entry_BN_40.pU = ⟨41, 100⟩ := ⟨rfl, rfl⟩

theorem entry_BN_40_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_40 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p40_BN_ok_181 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
