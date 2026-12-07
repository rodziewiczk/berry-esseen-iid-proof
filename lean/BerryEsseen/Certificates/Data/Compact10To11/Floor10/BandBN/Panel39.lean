module

public import BerryEsseen.Certificates.Data.Compact10To11.Floor10.BandBN.Common

public section
noncomputable section

namespace BerryEsseen.Data.Compact10To11.Floor10

open MeasureTheory BerryEsseen BerryEsseen.FiniteAcq

open PanelParametersBN

private def pl_BN_39 : SInt := ⟨false, 449639386796670320⟩
private def pu_BN_39 : SInt := ⟨false, 461168601842738791⟩
private def mu_BN_39 : SInt := ⟨false, 564813879953724058⟩

@[expose] def exp_BN_39 : DirectPanelExports1011 :=
  { dBoxHi := ⟨15333647, 10000000⟩, alInit := ⟨1975713, 5000000⟩, blInit := ⟨294881, 312500⟩, mlInit := ⟨2177119, 5000000⟩,
    rlOut := ⟨10999999, 10000000⟩, ruOut := ⟨11500001, 10000000⟩, bOutLo := ⟨false, 192013, 10000000⟩, bOutHi := ⟨false, 2880197, 10000000⟩,
    hMinusOut := ⟨1644437, 1000000⟩, hPlusOut := ⟨2437671, 2000000⟩,
    boxQuads := [
      { a := ⟨false, 1064277, 1000000⟩, fPlus := ⟨false, 10921, 12500⟩, fMinus := ⟨false, 1159287, 1000000⟩, qBudget := ⟨3503, 10000⟩ },
      { a := ⟨false, 557141, 500000⟩, fPlus := ⟨false, 10921, 12500⟩, fMinus := ⟨false, 1159287, 1000000⟩, qBudget := ⟨16391, 40000⟩ },
      { a := ⟨false, 266177, 250000⟩, fPlus := ⟨false, 436883, 500000⟩, fMinus := ⟨false, 1159731, 1000000⟩, qBudget := ⟨87641, 250000⟩ },
      { a := ⟨false, 1114743, 1000000⟩, fPlus := ⟨false, 436883, 500000⟩, fMinus := ⟨false, 1159731, 1000000⟩, qBudget := ⟨410051, 1000000⟩ },
      { a := ⟨false, 1014459, 1000000⟩, fPlus := ⟨false, 437861, 500000⟩, fMinus := ⟨false, 1169833, 1000000⟩, qBudget := ⟨35657, 100000⟩ },
      { a := ⟨false, 106243, 100000⟩, fPlus := ⟨false, 437861, 500000⟩, fMinus := ⟨false, 1169833, 1000000⟩, qBudget := ⟨41633, 100000⟩ }
    ] }

private def p39_BN_t_80 : FiniteInitTree4 :=
  (.split 1 ⟨false, 0, 1⟩ (.split 2 ⟨true, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)))) .leafEmpty))) (.split 2 ⟨true, 13, 40⟩ .leafEmpty (.split 1 ⟨false, 307221, 2000000⟩ (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ (.split 2 ⟨true, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafEmpty)))) .leafEmpty)) (.split 2 ⟨true, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty .leafEmpty))) .leafEmpty)))

private theorem p39_BN_ok_80 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_80 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_81 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 40⟩ (.split 1 ⟨true, 307221, 2000000⟩ .leafEmpty (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty .leafEmpty)) .leafEmpty)) .leafEmpty) .leafEmpty)) .leafEmpty)

private theorem p39_BN_ok_81 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_81 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_82 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty))))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 13, 320⟩ .leafEmpty .leafEmpty) (.split 2 ⟨false, 13, 320⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk))))))

private theorem p39_BN_ok_82 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_82 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_83 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk))))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 16000000⟩ .leafEmpty .leafOk) .leafEmpty) .leafEmpty) (.split 2 ⟨false, 39, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk))))))

private theorem p39_BN_ok_83 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_83 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_84 : FiniteInitTree4 := .split 2 ⟨false, 13, 160⟩ p39_BN_t_82 p39_BN_t_83

private theorem p39_BN_ok_84 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_84 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 160⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_82 p39_BN_ok_83

private def p39_BN_t_85 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 39, 320⟩ .leafOk .leafOk) .leafEmpty))))

private theorem p39_BN_ok_85 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_85 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_86 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p39_BN_t_84 p39_BN_t_85

private theorem p39_BN_ok_86 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_86 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_84 p39_BN_ok_85

private def p39_BN_t_87 : FiniteInitTree4 :=
  (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)))) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 1 ⟨false, 921663, 16000000⟩ .leafEmpty .leafOk)))))) .leafEmpty)

private theorem p39_BN_ok_87 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_87 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_88 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 64⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 64⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk))))))

private theorem p39_BN_ok_88 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_88 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_89 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) .leafOk) (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk))))))

private theorem p39_BN_ok_89 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_89 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_90 : FiniteInitTree4 := .split 2 ⟨false, 39, 160⟩ p39_BN_t_88 p39_BN_t_89

private theorem p39_BN_ok_90 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_90 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 39, 160⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 39, 160⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_88 p39_BN_ok_89

private def p39_BN_t_91 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ p39_BN_t_87 p39_BN_t_90

private theorem p39_BN_ok_91 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_91 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_87 p39_BN_ok_90

private def p39_BN_t_92 : FiniteInitTree4 := .split 2 ⟨false, 13, 80⟩ p39_BN_t_86 p39_BN_t_91

private theorem p39_BN_ok_92 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_92 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 80⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_86 p39_BN_ok_91

private def p39_BN_t_93 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk .leafEmpty) .leafEmpty)))) (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 13, 64⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk) (.split 2 ⟨false, 13, 64⟩ .leafOk .leafOk)) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk)) .leafEmpty) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 91, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 91, 320⟩ .leafOk .leafOk)) .leafEmpty)))))

private theorem p39_BN_ok_93 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_93 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_94 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p39_BN_t_92 p39_BN_t_93

private theorem p39_BN_ok_94 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_94 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_92 p39_BN_ok_93

private def p39_BN_t_95 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafEmpty)))) .leafEmpty))

private theorem p39_BN_ok_95 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_95 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_96 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 39, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 13, 64⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 91, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty)))) .leafEmpty))

private theorem p39_BN_ok_96 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_96 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_97 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p39_BN_t_95 p39_BN_t_96

private theorem p39_BN_ok_97 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_97 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_95 p39_BN_ok_96

private def p39_BN_t_98 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p39_BN_t_94 p39_BN_t_97

private theorem p39_BN_ok_98 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_98 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_94 p39_BN_ok_97

private def p39_BN_t_99 : FiniteInitTree4 :=
  (.split 3 ⟨false, 43, 92⟩ (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafEmpty))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty)) (.split 1 ⟨false, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) .leafOk)))) .leafEmpty)) .leafEmpty) (.split 2 ⟨false, 39, 80⟩ (.split 1 ⟨false, 307221, 4000000⟩ .leafEmpty (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 89, 184⟩ .leafOk .leafEmpty)) .leafEmpty)) .leafEmpty))

private theorem p39_BN_ok_99 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_99 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_100 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 13, 32⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 117, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk))))) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)))))) (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty)))))

private theorem p39_BN_ok_100 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_100 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_101 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 4000000⟩ (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 83, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk))) .leafEmpty))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 83, 184⟩ .leafEmpty (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty))))))))

private theorem p39_BN_ok_101 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_101 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_102 : FiniteInitTree4 := .split 2 ⟨false, 39, 80⟩ p39_BN_t_100 p39_BN_t_101

private theorem p39_BN_ok_102 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ } p39_BN_t_102 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_100 p39_BN_ok_101

private def p39_BN_t_103 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ .leafOk .leafOk) (.split 2 ⟨false, 117, 320⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 117, 320⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)) (.split 2 ⟨false, 117, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty))))))

private theorem p39_BN_ok_103 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_103 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_104 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 1600000⟩ (.split 2 ⟨false, 143, 320⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafOk (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 143, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 16000000⟩ .leafOk .leafOk))))))

private theorem p39_BN_ok_104 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_104 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_105 : FiniteInitTree4 := .split 2 ⟨false, 13, 32⟩ p39_BN_t_103 p39_BN_t_104

private theorem p39_BN_ok_105 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_105 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 32⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 32⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_103 p39_BN_ok_104

private def p39_BN_t_106 : FiniteInitTree4 :=
  (.split 2 ⟨false, 13, 32⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) .leafEmpty)) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 143, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty) .leafEmpty)))

private theorem p39_BN_ok_106 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_106 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_107 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ p39_BN_t_105 p39_BN_t_106

private theorem p39_BN_ok_107 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_107 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_105 p39_BN_ok_106

private def p39_BN_t_108 : FiniteInitTree4 :=
  (.split 2 ⟨false, 91, 160⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨false, 169, 320⟩ .leafOk .leafOk)))) .leafEmpty)

private theorem p39_BN_ok_108 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_108 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_109 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk))) .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 89, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 169, 320⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)))) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 169, 320⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafOk .leafEmpty))) .leafEmpty)))

private theorem p39_BN_ok_109 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 91, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_109 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_110 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 2150547, 8000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 89, 184⟩ (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafOk .leafEmpty)) (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 921663, 3200000⟩ .leafEmpty .leafEmpty)))) (.split 1 ⟨false, 2150547, 8000000⟩ (.split 2 ⟨false, 39, 64⟩ (.split 0 ⟨false, 91, 80⟩ (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 3993873, 16000000⟩ .leafEmpty .leafEmpty)) .leafEmpty) .leafEmpty)))

private theorem p39_BN_ok_110 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 91, 160⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_110 = true := by
  prawitz_kernel_rfl

private def p39_BN_t_111 : FiniteInitTree4 := .split 2 ⟨false, 91, 160⟩ p39_BN_t_109 p39_BN_t_110

private theorem p39_BN_ok_111 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_111 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 91, 160⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 91, 160⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_109 p39_BN_ok_110

private def p39_BN_t_112 : FiniteInitTree4 := .split 1 ⟨false, 921663, 4000000⟩ p39_BN_t_108 p39_BN_t_111

private theorem p39_BN_ok_112 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_112 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_108 p39_BN_ok_111

private def p39_BN_t_113 : FiniteInitTree4 := .split 2 ⟨false, 39, 80⟩ p39_BN_t_107 p39_BN_t_112

private theorem p39_BN_ok_113 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ } p39_BN_t_113 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 39, 80⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 39, 80⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_107 p39_BN_ok_112

private def p39_BN_t_114 : FiniteInitTree4 := .split 3 ⟨false, 43, 92⟩ p39_BN_t_102 p39_BN_t_113

private theorem p39_BN_ok_114 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_114 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨43, 92⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨43, 92⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_102 p39_BN_ok_113

private def p39_BN_t_115 : FiniteInitTree4 := .split 1 ⟨false, 307221, 2000000⟩ p39_BN_t_99 p39_BN_t_114

private theorem p39_BN_ok_115 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_115 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_99 p39_BN_ok_114

private def p39_BN_t_116 : FiniteInitTree4 := .split 2 ⟨false, 13, 40⟩ p39_BN_t_98 p39_BN_t_115

private theorem p39_BN_ok_116 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_116 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 40⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 13, 40⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_98 p39_BN_ok_115

private def p39_BN_t_117 : FiniteInitTree4 := .split 1 ⟨false, 0, 1⟩ p39_BN_t_81 p39_BN_t_116

private theorem p39_BN_ok_117 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ } p39_BN_t_117 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_81 p39_BN_ok_116

private def p39_BN_t_118 : FiniteInitTree4 := .split 2 ⟨false, 0, 1⟩ p39_BN_t_80 p39_BN_t_117

private theorem p39_BN_ok_118 :
    checkRichExportTree 8 10 hc_BN ki_BN rfb_BN negRaysBN posRaysBN pl_BN_39 pu_BN_39 mu_BN_39 c0_BN cap_BN exp_BN_39 rootBox1011_BN p39_BN_t_118 = true :=
  checkRichExportTree_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨true, 13, 20⟩, gu := ⟨false, 0, 1⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 0, 1⟩, gu := ⟨false, 13, 20⟩, ml := ⟨10, 23⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) p39_BN_ok_80 p39_BN_ok_117

def entry_BN_39 : DirectPanelEntry1011 :=
  ⟨⟨39, 100⟩, ⟨2, 5⟩, .panel 8 4 exp_BN_39 (some 72) (some 92) false p39_BN_t_118⟩

theorem entry_BN_39_bounds : entry_BN_39.pL = ⟨39, 100⟩ ∧ entry_BN_39.pU = ⟨2, 5⟩ := ⟨rfl, rfl⟩

theorem entry_BN_39_ok :
    checkDirectPanelEntry1011Discharged BerryEsseen.Data.Compact10To11.Floor10.suppTbl cfgBN verifiedSpecsBN entry_BN_39 = true :=
  checkDirectPanelEntry1011Discharged_of_panel (by decide) (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    p39_BN_ok_118 (by decide +kernel)

end BerryEsseen.Data.Compact10To11.Floor10

end
