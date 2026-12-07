module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 7094. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7030 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 733, 640⟩ .leafOk (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7030 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7030 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7030 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7030 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7031 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafEmpty (.split 3 ⟨false, 30336941, 64000000⟩ .leafEmpty (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_7031 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7031 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7031 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7031 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7032 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7030 ft_BN_7031

theorem fok_BN_7032 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7032 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7030 fok_BN_7031

theorem fxok_BN_7032 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7032 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7030 fxok_BN_7031

@[expose] def ft_BN_7033 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3151, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7033 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7033 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7033 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7033 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7034 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7034 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7034 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7034 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7034 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7035 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))))

theorem fok_BN_7035 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7035 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7035 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7035 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7036 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_7034 ft_BN_7035

theorem fok_BN_7036 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7036 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7034 fok_BN_7035

theorem fxok_BN_7036 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7036 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7034 fxok_BN_7035

@[expose] def ft_BN_7037 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7033 ft_BN_7036

theorem fok_BN_7037 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7037 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7033 fok_BN_7036

theorem fxok_BN_7037 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7037 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7033 fxok_BN_7036

@[expose] def ft_BN_7038 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7032 ft_BN_7037

theorem fok_BN_7038 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7038 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7032 fok_BN_7037

theorem fxok_BN_7038 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7038 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7032 fxok_BN_7037

@[expose] def ft_BN_7039 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7039 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7039 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7039 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7039 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7040 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7040 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7040 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7040 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7040 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7041 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_7039 ft_BN_7040

theorem fok_BN_7041 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7041 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7039 fok_BN_7040

theorem fxok_BN_7041 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7041 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7039 fxok_BN_7040

@[expose] def ft_BN_7042 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7042 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7042 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7042 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7042 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7043 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))))

theorem fok_BN_7043 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7043 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7043 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7043 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7044 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_7042 ft_BN_7043

theorem fok_BN_7044 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7044 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7042 fok_BN_7043

theorem fxok_BN_7044 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7044 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7042 fxok_BN_7043

@[expose] def ft_BN_7045 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7041 ft_BN_7044

theorem fok_BN_7045 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7045 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7041 fok_BN_7044

theorem fxok_BN_7045 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7045 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7041 fxok_BN_7044

@[expose] def ft_BN_7046 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ .leafOk (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ (.split 2 ⟨false, 6279, 10240⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7046 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7046 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7046 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7046 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7047 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60836927, 128000000⟩ .leafOk .leafOk))))))

theorem fok_BN_7047 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7047 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7047 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7047 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7048 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_7046 ft_BN_7047

theorem fok_BN_7048 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7048 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7046 fok_BN_7047

theorem fxok_BN_7048 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7048 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7046 fxok_BN_7047

@[expose] def ft_BN_7049 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6279, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_7049 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7049 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7049 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7049 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7050 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 1265, 2048⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7050 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7050 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7050 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7050 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7051 : FiniteInitTree4 := .split 2 ⟨false, 3151, 5120⟩ ft_BN_7049 ft_BN_7050

theorem fok_BN_7051 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7051 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7049 fok_BN_7050

theorem fxok_BN_7051 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7051 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 3151, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3151, 5120⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7049 fxok_BN_7050

@[expose] def ft_BN_7052 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7048 ft_BN_7051

theorem fok_BN_7052 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7052 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7048 fok_BN_7051

theorem fxok_BN_7052 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7052 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7048 fxok_BN_7051

@[expose] def ft_BN_7053 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7045 ft_BN_7052

theorem fok_BN_7053 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7053 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7045 fok_BN_7052

theorem fxok_BN_7053 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7053 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7045 fxok_BN_7052

@[expose] def ft_BN_7054 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7038 ft_BN_7053

theorem fok_BN_7054 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7054 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7038 fok_BN_7053

theorem fxok_BN_7054 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7054 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7038 fxok_BN_7053

@[expose] def ft_BN_7055 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3197, 5120⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk)))

theorem fok_BN_7055 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7055 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7055 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7055 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7056 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafEmpty (.split 3 ⟨false, 30402159, 64000000⟩ .leafOk (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_7056 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7056 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7056 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7056 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7057 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7055 ft_BN_7056

theorem fok_BN_7057 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7057 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7055 fok_BN_7056

theorem fxok_BN_7057 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7057 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7055 fxok_BN_7056

@[expose] def ft_BN_7058 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_7058 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7058 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7058 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7058 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7059 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6371, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6371, 10240⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30336941, 64000000⟩ .leafOk (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk))))

theorem fok_BN_7059 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7059 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7059 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7059 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7060 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7058 ft_BN_7059

theorem fok_BN_7060 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7060 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7058 fok_BN_7059

theorem fxok_BN_7060 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7060 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7058 fxok_BN_7059

@[expose] def ft_BN_7061 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 37173741, 128000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37173741, 128000000⟩ .leafOk (.split 2 ⟨false, 6371, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60771709, 128000000⟩ .leafOk (.split 1 ⟨false, 74654703, 256000000⟩ .leafEmpty .leafOk))))) .leafOk)) .leafEmpty)

theorem fok_BN_7061 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7061 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7061 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7061 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7062 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk (.split 2 ⟨false, 6371, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7062 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7062 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7062 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7062 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7063 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ .leafOk (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 37788183, 128000000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60836927, 128000000⟩ .leafOk .leafOk))) .leafOk)))

theorem fok_BN_7063 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7063 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7063 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7063 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7064 : FiniteInitTree4 := .split 2 ⟨false, 3197, 5120⟩ ft_BN_7062 ft_BN_7063

theorem fok_BN_7064 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7064 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7062 fok_BN_7063

theorem fxok_BN_7064 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7064 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7062 fxok_BN_7063

@[expose] def ft_BN_7065 : FiniteInitTree4 := .split 1 ⟨false, 18740481, 64000000⟩ ft_BN_7061 ft_BN_7064

theorem fok_BN_7065 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7065 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7061 fok_BN_7064

theorem fxok_BN_7065 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7065 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 18740481, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18740481, 64000000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7061 fxok_BN_7064

@[expose] def ft_BN_7066 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7060 ft_BN_7065

theorem fok_BN_7066 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7066 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7060 fok_BN_7065

theorem fxok_BN_7066 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7066 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7060 fxok_BN_7065

@[expose] def ft_BN_7067 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7057 ft_BN_7066

theorem fok_BN_7067 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7067 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7057 fok_BN_7066

theorem fxok_BN_7067 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7067 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7057 fxok_BN_7066

@[expose] def ft_BN_7068 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_7054 ft_BN_7067

theorem fok_BN_7068 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7068 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7054 fok_BN_7067

theorem fxok_BN_7068 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7068 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7054 fxok_BN_7067

@[expose] def ft_BN_7069 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7069 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7069 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7069 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7069 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7070 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7070 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7070 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7070 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7070 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7071 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3197, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafEmpty (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafEmpty))))

theorem fok_BN_7071 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7071 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7071 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7071 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7072 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7072 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7072 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7072 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7072 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7073 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7071 ft_BN_7072

theorem fok_BN_7073 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7073 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7071 fok_BN_7072

theorem fxok_BN_7073 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7073 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7071 fxok_BN_7072

@[expose] def ft_BN_7074 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7070 ft_BN_7073

theorem fok_BN_7074 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7074 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7070 fok_BN_7073

theorem fxok_BN_7074 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7074 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7070 fxok_BN_7073

@[expose] def ft_BN_7075 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30336941, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_7075 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7075 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7075 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7075 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7076 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafEmpty (.split 0 ⟨false, 1469, 1280⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafOk (.split 0 ⟨false, 1469, 1280⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_7076 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7076 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7076 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7076 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7077 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 60641273, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 60641273, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_7077 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ } ft_BN_7077 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7077 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ } ft_BN_7077 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7078 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6417, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 60706491, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 60706491, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafOk) .leafOk))) .leafEmpty)

theorem fok_BN_7078 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7078 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7078 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7078 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7079 : FiniteInitTree4 := .split 3 ⟨false, 30336941, 64000000⟩ ft_BN_7077 ft_BN_7078

theorem fok_BN_7079 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7079 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7077 fok_BN_7078

theorem fxok_BN_7079 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7079 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7077 fxok_BN_7078

@[expose] def ft_BN_7080 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7076 ft_BN_7079

theorem fok_BN_7080 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7080 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7076 fok_BN_7079

theorem fxok_BN_7080 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7080 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7076 fxok_BN_7079

@[expose] def ft_BN_7081 : FiniteInitTree4 := .split 2 ⟨false, 3197, 5120⟩ ft_BN_7075 ft_BN_7080

theorem fok_BN_7081 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7081 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7075 fok_BN_7080

theorem fxok_BN_7081 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7081 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7075 fxok_BN_7080

@[expose] def ft_BN_7082 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7082 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7082 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7082 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7082 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7083 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7081 ft_BN_7082

theorem fok_BN_7083 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7083 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7081 fok_BN_7082

theorem fxok_BN_7083 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7083 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7081 fxok_BN_7082

@[expose] def ft_BN_7084 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6371, 10240⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_7084 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7084 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7084 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7084 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7085 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6417, 10240⟩ .leafEmpty (.split 0 ⟨false, 1469, 1280⟩ .leafEmpty .leafOk))))

theorem fok_BN_7085 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7085 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7085 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7085 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7086 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6417, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6417, 10240⟩ .leafEmpty (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk))))

theorem fok_BN_7086 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7086 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7086 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7086 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7087 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7085 ft_BN_7086

theorem fok_BN_7087 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7087 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7085 fok_BN_7086

theorem fxok_BN_7087 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7087 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7085 fxok_BN_7086

@[expose] def ft_BN_7088 : FiniteInitTree4 := .split 2 ⟨false, 3197, 5120⟩ ft_BN_7084 ft_BN_7087

theorem fok_BN_7088 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7088 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7084 fok_BN_7087

theorem fxok_BN_7088 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7088 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 3197, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3197, 5120⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7084 fxok_BN_7087

@[expose] def ft_BN_7089 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7089 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7089 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7089 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7089 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7090 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7088 ft_BN_7089

theorem fok_BN_7090 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7090 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7088 fok_BN_7089

theorem fxok_BN_7090 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7090 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7088 fxok_BN_7089

@[expose] def ft_BN_7091 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7083 ft_BN_7090

theorem fok_BN_7091 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7091 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7083 fok_BN_7090

theorem fxok_BN_7091 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7091 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7083 fxok_BN_7090

@[expose] def ft_BN_7092 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7074 ft_BN_7091

theorem fok_BN_7092 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7092 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7074 fok_BN_7091

theorem fxok_BN_7092 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7092 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7074 fxok_BN_7091

@[expose] def ft_BN_7093 : FiniteInitTree4 := .split 2 ⟨false, 1587, 2560⟩ ft_BN_7069 ft_BN_7092

theorem fok_BN_7093 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7093 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7069 fok_BN_7092

theorem fxok_BN_7093 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7093 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 1587, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1587, 2560⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7069 fxok_BN_7092

@[expose] def ft_BN_7094 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_7068 ft_BN_7093

theorem fok_BN_7094 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7094 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7068 fok_BN_7093

theorem fxok_BN_7094 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7094 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 391, 640⟩, gu := ⟨false, 161, 256⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7068 fxok_BN_7093

end BerryEsseen.Data.Finite12To14.Floor12

end
