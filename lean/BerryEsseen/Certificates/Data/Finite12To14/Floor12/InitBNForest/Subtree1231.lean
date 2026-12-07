module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 1231. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_1121 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1121 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1121 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1121 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1121 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1122 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_1122 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1122 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1122 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1122 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1123 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 179, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty) (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1123 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1123 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1123 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1123 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1124 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 179, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ .leafOk .leafOk))))

theorem fok_BN_1124 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1124 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1124 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1124 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1125 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1123 ft_BN_1124

theorem fok_BN_1125 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1125 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1123 fok_BN_1124

theorem fxok_BN_1125 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1125 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1123 fxok_BN_1124

@[expose] def ft_BN_1126 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_1122 ft_BN_1125

theorem fok_BN_1126 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1126 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1122 fok_BN_1125

theorem fxok_BN_1126 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1126 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1122 fxok_BN_1125

@[expose] def ft_BN_1127 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk))

theorem fok_BN_1127 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1127 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1127 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1127 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1128 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 2 ⟨false, 437, 1280⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 179, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk)) .leafOk)))

theorem fok_BN_1128 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1128 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1128 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1128 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1129 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_1127 ft_BN_1128

theorem fok_BN_1129 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1129 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1127 fok_BN_1128

theorem fxok_BN_1129 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1129 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1127 fxok_BN_1128

@[expose] def ft_BN_1130 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_1126 ft_BN_1129

theorem fok_BN_1130 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1130 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1126 fok_BN_1129

theorem fxok_BN_1130 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1130 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1126 fxok_BN_1129

@[expose] def ft_BN_1131 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_1121 ft_BN_1130

theorem fok_BN_1131 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1131 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1121 fok_BN_1130

theorem fxok_BN_1131 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1131 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1121 fxok_BN_1130

@[expose] def ft_BN_1132 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 640⟩ .leafOk .leafEmpty)

theorem fok_BN_1132 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1132 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1132 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1132 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1133 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_1133 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1133 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1133 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1133 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1134 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk) .leafOk))

theorem fok_BN_1134 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1134 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1134 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1134 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1135 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_1133 ft_BN_1134

theorem fok_BN_1135 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1135 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1133 fok_BN_1134

theorem fxok_BN_1135 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1135 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1133 fxok_BN_1134

@[expose] def ft_BN_1136 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_1132 ft_BN_1135

theorem fok_BN_1136 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1136 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1132 fok_BN_1135

theorem fxok_BN_1136 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1136 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1132 fxok_BN_1135

@[expose] def ft_BN_1137 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_1131 ft_BN_1136

theorem fok_BN_1137 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1137 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1131 fok_BN_1136

theorem fxok_BN_1137 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1137 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1131 fxok_BN_1136

@[expose] def ft_BN_1138 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 2 ⟨false, 391, 1280⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_1138 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1138 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1138 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1138 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1139 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_1139 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1139 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1139 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1139 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1140 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafOk (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk))))

theorem fok_BN_1140 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1140 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1140 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1140 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1141 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1139 ft_BN_1140

theorem fok_BN_1141 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1141 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1139 fok_BN_1140

theorem fxok_BN_1141 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1141 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1139 fxok_BN_1140

@[expose] def ft_BN_1142 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk))

theorem fok_BN_1142 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1142 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1142 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1142 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1143 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1143 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1143 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1143 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1143 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1144 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1142 ft_BN_1143

theorem fok_BN_1144 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1144 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1142 fok_BN_1143

theorem fxok_BN_1144 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1144 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1142 fxok_BN_1143

@[expose] def ft_BN_1145 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1141 ft_BN_1144

theorem fok_BN_1145 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1145 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1141 fok_BN_1144

theorem fxok_BN_1145 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1145 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1141 fxok_BN_1144

@[expose] def ft_BN_1146 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk (.split 2 ⟨false, 759, 2560⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk (.split 2 ⟨false, 759, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1146 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1146 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1146 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1146 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1147 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1147 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1147 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1147 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1147 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1148 : FiniteInitTree4 := .split 2 ⟨false, 391, 1280⟩ ft_BN_1146 ft_BN_1147

theorem fok_BN_1148 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1148 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1146 fok_BN_1147

theorem fxok_BN_1148 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1148 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1146 fxok_BN_1147

@[expose] def ft_BN_1149 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 759, 2560⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1149 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1149 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1149 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1149 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1150 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 759, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 759, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 759, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 759, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1150 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1150 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1150 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1150 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1151 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1149 ft_BN_1150

theorem fok_BN_1151 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1151 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1149 fok_BN_1150

theorem fxok_BN_1151 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1151 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1149 fxok_BN_1150

@[expose] def ft_BN_1152 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk) (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk)))

theorem fok_BN_1152 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1152 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1152 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1152 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1153 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 161, 512⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)) (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 161, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 161, 512⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk))))

theorem fok_BN_1153 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1153 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1153 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1153 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1154 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1152 ft_BN_1153

theorem fok_BN_1154 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1154 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1152 fok_BN_1153

theorem fxok_BN_1154 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1154 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1152 fxok_BN_1153

@[expose] def ft_BN_1155 : FiniteInitTree4 := .split 2 ⟨false, 391, 1280⟩ ft_BN_1151 ft_BN_1154

theorem fok_BN_1155 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1155 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1151 fok_BN_1154

theorem fxok_BN_1155 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1155 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1151 fxok_BN_1154

@[expose] def ft_BN_1156 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1148 ft_BN_1155

theorem fok_BN_1156 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1156 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1148 fok_BN_1155

theorem fxok_BN_1156 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1156 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1148 fxok_BN_1155

@[expose] def ft_BN_1157 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk) .leafOk))

theorem fok_BN_1157 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1157 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1157 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1157 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1158 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 759, 2560⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 759, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))

theorem fok_BN_1158 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1158 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1158 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1158 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1159 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 161, 512⟩ .leafOk .leafOk)) .leafOk)

theorem fok_BN_1159 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1159 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1159 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1159 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1160 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 161, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 9523851, 64000000⟩ .leafOk .leafOk) .leafOk)))) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk))

theorem fok_BN_1160 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1160 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1160 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1160 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1161 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1159 ft_BN_1160

theorem fok_BN_1161 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1161 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1159 fok_BN_1160

theorem fxok_BN_1161 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1161 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1159 fxok_BN_1160

@[expose] def ft_BN_1162 : FiniteInitTree4 := .split 2 ⟨false, 391, 1280⟩ ft_BN_1158 ft_BN_1161

theorem fok_BN_1162 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1162 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1158 fok_BN_1161

theorem fxok_BN_1162 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1162 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1158 fxok_BN_1161

@[expose] def ft_BN_1163 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1157 ft_BN_1162

theorem fok_BN_1163 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1163 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1157 fok_BN_1162

theorem fxok_BN_1163 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1163 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1157 fxok_BN_1162

@[expose] def ft_BN_1164 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1156 ft_BN_1163

theorem fok_BN_1164 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1164 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1156 fok_BN_1163

theorem fxok_BN_1164 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1164 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1156 fxok_BN_1163

@[expose] def ft_BN_1165 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1145 ft_BN_1164

theorem fok_BN_1165 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1165 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1145 fok_BN_1164

theorem fxok_BN_1165 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1165 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1145 fxok_BN_1164

@[expose] def ft_BN_1166 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1166 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1166 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1166 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1166 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1167 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafOk (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))

theorem fok_BN_1167 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1167 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1167 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1167 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1168 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk)))

theorem fok_BN_1168 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1168 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1168 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1168 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1169 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1167 ft_BN_1168

theorem fok_BN_1169 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1169 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1167 fok_BN_1168

theorem fxok_BN_1169 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1169 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1167 fxok_BN_1168

@[expose] def ft_BN_1170 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1166 ft_BN_1169

theorem fok_BN_1170 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1170 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1166 fok_BN_1169

theorem fxok_BN_1170 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1170 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1166 fxok_BN_1169

@[expose] def ft_BN_1171 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1171 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1171 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1171 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1171 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1172 : FiniteInitTree4 :=
  (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk)) .leafOk)) (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_1172 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1172 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1172 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1172 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1173 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1171 ft_BN_1172

theorem fok_BN_1173 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1173 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1171 fok_BN_1172

theorem fxok_BN_1173 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1173 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1171 fxok_BN_1172

@[expose] def ft_BN_1174 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1170 ft_BN_1173

theorem fok_BN_1174 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1174 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1170 fok_BN_1173

theorem fxok_BN_1174 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1174 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1170 fxok_BN_1173

@[expose] def ft_BN_1175 : FiniteInitTree4 :=
  (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 3993873, 32000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_1175 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1175 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1175 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1175 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1176 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1176 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1176 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1176 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1176 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1177 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 851, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1177 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1177 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1177 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1177 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1178 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 851, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 9523851, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 9523851, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1178 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1178 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1178 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1178 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1179 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1177 ft_BN_1178

theorem fok_BN_1179 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1179 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1177 fok_BN_1178

theorem fxok_BN_1179 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1179 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1177 fxok_BN_1178

@[expose] def ft_BN_1180 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1176 ft_BN_1179

theorem fok_BN_1180 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1180 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1176 fok_BN_1179

theorem fxok_BN_1180 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1180 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1176 fxok_BN_1179

@[expose] def ft_BN_1181 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty (.split 2 ⟨false, 897, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1181 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1181 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1181 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1181 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1182 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 897, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)))

theorem fok_BN_1182 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1182 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1182 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1182 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1183 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 897, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 9523851, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk .leafOk) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 9523851, 64000000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_1183 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1183 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1183 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1183 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1184 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1182 ft_BN_1183

theorem fok_BN_1184 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1184 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1182 fok_BN_1183

theorem fxok_BN_1184 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1184 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1182 fxok_BN_1183

@[expose] def ft_BN_1185 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1181 ft_BN_1184

theorem fok_BN_1185 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1185 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1181 fok_BN_1184

theorem fxok_BN_1185 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1185 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1181 fxok_BN_1184

@[expose] def ft_BN_1186 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1180 ft_BN_1185

theorem fok_BN_1186 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1186 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1180 fok_BN_1185

theorem fxok_BN_1186 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1186 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1180 fxok_BN_1185

@[expose] def ft_BN_1187 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1175 ft_BN_1186

theorem fok_BN_1187 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1187 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1175 fok_BN_1186

theorem fxok_BN_1187 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1187 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1175 fxok_BN_1186

@[expose] def ft_BN_1188 : FiniteInitTree4 :=
  (.split 2 ⟨false, 437, 1280⟩ .leafOk .leafEmpty)

theorem fok_BN_1188 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1188 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1188 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1188 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1189 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 851, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 851, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk .leafOk) .leafOk) .leafOk)) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))

theorem fok_BN_1189 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1189 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1189 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1189 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1190 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ .leafOk (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))

theorem fok_BN_1190 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1190 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1190 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1190 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1191 : FiniteInitTree4 := .split 2 ⟨false, 437, 1280⟩ ft_BN_1189 ft_BN_1190

theorem fok_BN_1191 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1191 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1189 fok_BN_1190

theorem fxok_BN_1191 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1191 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 437, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 437, 1280⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1189 fxok_BN_1190

@[expose] def ft_BN_1192 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1188 ft_BN_1191

theorem fok_BN_1192 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1192 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1188 fok_BN_1191

theorem fxok_BN_1192 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1192 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1188 fxok_BN_1191

@[expose] def ft_BN_1193 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1187 ft_BN_1192

theorem fok_BN_1193 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1193 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1187 fok_BN_1192

theorem fxok_BN_1193 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1193 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1187 fxok_BN_1192

@[expose] def ft_BN_1194 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1174 ft_BN_1193

theorem fok_BN_1194 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1194 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1174 fok_BN_1193

theorem fxok_BN_1194 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1194 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1174 fxok_BN_1193

@[expose] def ft_BN_1195 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_1165 ft_BN_1194

theorem fok_BN_1195 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1195 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1165 fok_BN_1194

theorem fxok_BN_1195 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1195 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1165 fxok_BN_1194

@[expose] def ft_BN_1196 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_1138 ft_BN_1195

theorem fok_BN_1196 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1196 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1138 fok_BN_1195

theorem fxok_BN_1196 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1196 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1138 fxok_BN_1195

@[expose] def ft_BN_1197 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 640⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty)

theorem fok_BN_1197 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1197 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1197 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1197 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1198 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk))) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk))

theorem fok_BN_1198 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1198 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1198 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1198 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1199 : FiniteInitTree4 :=
  (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7380429, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_1199 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1199 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1199 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1199 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1200 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ .leafOk (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))

theorem fok_BN_1200 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1200 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1200 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1200 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1201 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))

theorem fok_BN_1201 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1201 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1201 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1201 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1202 : FiniteInitTree4 := .split 2 ⟨false, 391, 1280⟩ ft_BN_1200 ft_BN_1201

theorem fok_BN_1202 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1202 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1200 fok_BN_1201

theorem fxok_BN_1202 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1202 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 391, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 391, 1280⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1200 fxok_BN_1201

@[expose] def ft_BN_1203 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_1199 ft_BN_1202

theorem fok_BN_1203 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1203 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1199 fok_BN_1202

theorem fxok_BN_1203 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1203 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1199 fxok_BN_1202

@[expose] def ft_BN_1204 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 391, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))))

theorem fok_BN_1204 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1204 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1204 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1204 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1205 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1203 ft_BN_1204

theorem fok_BN_1205 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1205 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1203 fok_BN_1204

theorem fxok_BN_1205 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1205 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1203 fxok_BN_1204

@[expose] def ft_BN_1206 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1198 ft_BN_1205

theorem fok_BN_1206 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1206 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1198 fok_BN_1205

theorem fxok_BN_1206 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1206 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1198 fxok_BN_1205

@[expose] def ft_BN_1207 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7380429, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7380429, 16000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk))

theorem fok_BN_1207 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1207 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1207 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1207 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1208 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk) .leafOk)))

theorem fok_BN_1208 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1208 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1208 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1208 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1209 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 437, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_1209 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1209 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1209 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1209 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1210 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1208 ft_BN_1209

theorem fok_BN_1210 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1210 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1208 fok_BN_1209

theorem fxok_BN_1210 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1210 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1208 fxok_BN_1209

@[expose] def ft_BN_1211 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1207 ft_BN_1210

theorem fok_BN_1211 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1211 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1207 fok_BN_1210

theorem fxok_BN_1211 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1211 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1207 fxok_BN_1210

@[expose] def ft_BN_1212 : FiniteInitTree4 := .split 2 ⟨false, 207, 640⟩ ft_BN_1206 ft_BN_1211

theorem fok_BN_1212 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1212 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1206 fok_BN_1211

theorem fxok_BN_1212 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1212 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 207, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 207, 640⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1206 fxok_BN_1211

@[expose] def ft_BN_1213 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_1197 ft_BN_1212

theorem fok_BN_1213 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1213 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1197 fok_BN_1212

theorem fxok_BN_1213 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1213 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1197 fxok_BN_1212

@[expose] def ft_BN_1214 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_1196 ft_BN_1213

theorem fok_BN_1214 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1214 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1196 fok_BN_1213

theorem fxok_BN_1214 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1214 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1196 fxok_BN_1213

@[expose] def ft_BN_1215 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_1137 ft_BN_1214

theorem fok_BN_1215 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1215 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1137 fok_BN_1214

theorem fxok_BN_1215 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1215 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1137 fxok_BN_1214

@[expose] def ft_BN_1216 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1216 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1216 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1216 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1216 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1217 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1217 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1217 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1217 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1217 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1218 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1218 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1218 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1218 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1218 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1219 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 2 ⟨false, 483, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_1219 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1219 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1219 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1219 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1220 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 2 ⟨false, 483, 1280⟩ (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_1220 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1220 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1220 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1220 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1221 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1219 ft_BN_1220

theorem fok_BN_1221 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1221 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1219 fok_BN_1220

theorem fxok_BN_1221 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1221 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1219 fxok_BN_1220

@[expose] def ft_BN_1222 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1218 ft_BN_1221

theorem fok_BN_1222 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1222 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1218 fok_BN_1221

theorem fxok_BN_1222 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1222 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1218 fxok_BN_1221

@[expose] def ft_BN_1223 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1223 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1223 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1223 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1223 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1224 : FiniteInitTree4 := .split 2 ⟨false, 253, 640⟩ ft_BN_1222 ft_BN_1223

theorem fok_BN_1224 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1224 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1222 fok_BN_1223

theorem fxok_BN_1224 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1224 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1222 fxok_BN_1223

@[expose] def ft_BN_1225 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_1217 ft_BN_1224

theorem fok_BN_1225 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1225 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1217 fok_BN_1224

theorem fxok_BN_1225 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1225 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1217 fxok_BN_1224

@[expose] def ft_BN_1226 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1226 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1226 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1226 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1226 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1227 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 640⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 2 ⟨false, 483, 1280⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty (.split 2 ⟨false, 483, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_1227 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1227 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1227 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1227 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1228 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_1226 ft_BN_1227

theorem fok_BN_1228 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1228 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1226 fok_BN_1227

theorem fxok_BN_1228 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1228 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1226 fxok_BN_1227

@[expose] def ft_BN_1229 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_1225 ft_BN_1228

theorem fok_BN_1229 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1229 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1225 fok_BN_1228

theorem fxok_BN_1229 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1229 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1225 fxok_BN_1228

@[expose] def ft_BN_1230 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_1216 ft_BN_1229

theorem fok_BN_1230 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1230 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1216 fok_BN_1229

theorem fxok_BN_1230 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1230 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1216 fxok_BN_1229

@[expose] def ft_BN_1231 : FiniteInitTree4 := .split 2 ⟨false, 23, 64⟩ ft_BN_1215 ft_BN_1230

theorem fok_BN_1231 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1231 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1215 fok_BN_1230

theorem fxok_BN_1231 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1231 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 80⟩, gu := ⟨false, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1215 fxok_BN_1230

end BerryEsseen.Data.Finite12To14.Floor12

end
