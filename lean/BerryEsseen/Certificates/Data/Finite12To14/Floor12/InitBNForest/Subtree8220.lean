module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 8220. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_8200 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_8200 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8200 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8200 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8200 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8201 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_8201 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8201 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8201 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8201 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8202 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8200 ft_BN_8201

theorem fok_BN_8202 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8202 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8200 fok_BN_8201

theorem fxok_BN_8202 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8202 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8200 fxok_BN_8201

@[expose] def ft_BN_8203 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk) .leafEmpty)

theorem fok_BN_8203 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8203 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8203 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8203 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8204 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8202 ft_BN_8203

theorem fok_BN_8204 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8204 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8202 fok_BN_8203

theorem fxok_BN_8204 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8204 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8202 fxok_BN_8203

@[expose] def ft_BN_8205 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30597813, 64000000⟩ .leafOk (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_8205 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8205 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8205 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8205 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8206 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_8206 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8206 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8206 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8206 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8207 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8205 ft_BN_8206

theorem fok_BN_8207 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8207 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8205 fok_BN_8206

theorem fxok_BN_8207 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8207 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8205 fxok_BN_8206

@[expose] def ft_BN_8208 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafEmpty) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty)

theorem fok_BN_8208 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8208 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8208 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8208 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8209 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8207 ft_BN_8208

theorem fok_BN_8209 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8209 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8207 fok_BN_8208

theorem fxok_BN_8209 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8209 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8207 fxok_BN_8208

@[expose] def ft_BN_8210 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_8204 ft_BN_8209

theorem fok_BN_8210 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8210 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8204 fok_BN_8209

theorem fxok_BN_8210 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8210 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8204 fxok_BN_8209

@[expose] def ft_BN_8211 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3197, 5120⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3197, 5120⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_8211 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8211 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8211 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8211 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8212 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafEmpty))))

theorem fok_BN_8212 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8212 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8212 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8212 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8213 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk)

theorem fok_BN_8213 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8213 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8213 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8213 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8214 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_8212 ft_BN_8213

theorem fok_BN_8214 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8214 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8212 fok_BN_8213

theorem fxok_BN_8214 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_8214 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8212 fxok_BN_8213

@[expose] def ft_BN_8215 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_8215 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8215 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8215 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8215 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8216 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_8214 ft_BN_8215

theorem fok_BN_8216 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8216 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8214 fok_BN_8215

theorem fxok_BN_8216 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8216 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8214 fxok_BN_8215

@[expose] def ft_BN_8217 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_8211 ft_BN_8216

theorem fok_BN_8217 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8217 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8211 fok_BN_8216

theorem fxok_BN_8217 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8217 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8211 fxok_BN_8216

@[expose] def ft_BN_8218 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_8210 ft_BN_8217

theorem fok_BN_8218 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8218 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8210 fok_BN_8217

theorem fxok_BN_8218 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8218 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8210 fxok_BN_8217

@[expose] def ft_BN_8219 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_8219 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8219 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8219 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8219 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8220 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_8218 ft_BN_8219

theorem fok_BN_8220 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8220 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_8218 fok_BN_8219

theorem fxok_BN_8220 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_8220 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_8218 fxok_BN_8219

end BerryEsseen.Data.Finite12To14.Floor12

end
