module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 3898. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_3800 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_3800 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3800 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3800 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3800 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3801 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14989121, 32000000⟩ .leafOk (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_3801 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3801 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3801 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3801 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3802 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ .leafOk (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_3802 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3802 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3802 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3802 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3803 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_3803 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3803 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3803 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3803 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3804 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_3802 ft_BN_3803

theorem fok_BN_3804 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3804 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3802 fok_BN_3803

theorem fxok_BN_3804 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3804 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3802 fxok_BN_3803

@[expose] def ft_BN_3805 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_3805 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3805 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3805 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3805 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3806 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3804 ft_BN_3805

theorem fok_BN_3806 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3806 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3804 fok_BN_3805

theorem fxok_BN_3806 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3806 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3804 fxok_BN_3805

@[expose] def ft_BN_3807 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_3801 ft_BN_3806

theorem fok_BN_3807 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3807 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3801 fok_BN_3806

theorem fxok_BN_3807 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3807 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3801 fxok_BN_3806

@[expose] def ft_BN_3808 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_3800 ft_BN_3807

theorem fok_BN_3808 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3808 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3800 fok_BN_3807

theorem fxok_BN_3808 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3808 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3800 fxok_BN_3807

@[expose] def ft_BN_3809 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 253, 512⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14989121, 32000000⟩ .leafOk .leafOk))))

theorem fok_BN_3809 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3809 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3809 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3809 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3810 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ .leafOk (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_3810 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3810 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3810 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3810 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3811 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk))

theorem fok_BN_3811 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3811 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3811 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3811 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3812 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3810 ft_BN_3811

theorem fok_BN_3812 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3812 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3810 fok_BN_3811

theorem fxok_BN_3812 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3812 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3810 fxok_BN_3811

@[expose] def ft_BN_3813 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_3809 ft_BN_3812

theorem fok_BN_3813 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3813 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3809 fok_BN_3812

theorem fxok_BN_3813 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3813 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3809 fxok_BN_3812

@[expose] def ft_BN_3814 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ .leafOk (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_3814 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3814 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3814 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3814 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3815 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_3815 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3815 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3815 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3815 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3816 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3814 ft_BN_3815

theorem fok_BN_3816 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3816 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3814 fok_BN_3815

theorem fxok_BN_3816 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3816 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3814 fxok_BN_3815

@[expose] def ft_BN_3817 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3817 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3817 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3817 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3817 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3818 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_3818 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3818 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3818 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3818 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3819 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3817 ft_BN_3818

theorem fok_BN_3819 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3819 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3817 fok_BN_3818

theorem fxok_BN_3819 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3819 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3817 fxok_BN_3818

@[expose] def ft_BN_3820 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3816 ft_BN_3819

theorem fok_BN_3820 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3820 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3816 fok_BN_3819

theorem fxok_BN_3820 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_3820 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3816 fxok_BN_3819

@[expose] def ft_BN_3821 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk) .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_3821 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3821 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3821 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3821 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3822 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_3822 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3822 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3822 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3822 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3823 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3821 ft_BN_3822

theorem fok_BN_3823 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3823 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3821 fok_BN_3822

theorem fxok_BN_3823 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3823 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3821 fxok_BN_3822

@[expose] def ft_BN_3824 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafEmpty .leafOk))))

theorem fok_BN_3824 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3824 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3824 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3824 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3825 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_3825 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3825 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3825 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3825 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3826 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3824 ft_BN_3825

theorem fok_BN_3826 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3826 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3824 fok_BN_3825

theorem fxok_BN_3826 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3826 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3824 fxok_BN_3825

@[expose] def ft_BN_3827 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3823 ft_BN_3826

theorem fok_BN_3827 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3827 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3823 fok_BN_3826

theorem fxok_BN_3827 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3827 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3823 fxok_BN_3826

@[expose] def ft_BN_3828 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_3820 ft_BN_3827

theorem fok_BN_3828 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3828 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3820 fok_BN_3827

theorem fxok_BN_3828 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3828 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3820 fxok_BN_3827

@[expose] def ft_BN_3829 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_3813 ft_BN_3828

theorem fok_BN_3829 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3829 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3813 fok_BN_3828

theorem fxok_BN_3829 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3829 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3813 fxok_BN_3828

@[expose] def ft_BN_3830 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_3808 ft_BN_3829

theorem fok_BN_3830 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3830 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3808 fok_BN_3829

theorem fxok_BN_3830 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3830 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3808 fxok_BN_3829

@[expose] def ft_BN_3831 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3831 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3831 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3831 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3831 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3832 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_3830 ft_BN_3831

theorem fok_BN_3832 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3832 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3830 fok_BN_3831

theorem fxok_BN_3832 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_3832 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3830 fxok_BN_3831

@[expose] def ft_BN_3833 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15119557, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_3833 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3833 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3833 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3833 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3834 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ .leafEmpty (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2461, 5120⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_3834 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3834 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3834 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3834 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3835 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3833 ft_BN_3834

theorem fok_BN_3835 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3835 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3833 fok_BN_3834

theorem fxok_BN_3835 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3835 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3833 fxok_BN_3834

@[expose] def ft_BN_3836 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_3836 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3836 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3836 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3836 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3837 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_3837 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3837 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3837 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3837 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3838 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3836 ft_BN_3837

theorem fok_BN_3838 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3838 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3836 fok_BN_3837

theorem fxok_BN_3838 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3838 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3836 fxok_BN_3837

@[expose] def ft_BN_3839 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_3835 ft_BN_3838

theorem fok_BN_3839 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3839 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3835 fok_BN_3838

theorem fxok_BN_3839 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3839 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3835 fxok_BN_3838

@[expose] def ft_BN_3840 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 483, 1024⟩ .leafOk .leafOk) .leafOk) .leafOk))

theorem fok_BN_3840 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3840 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3840 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3840 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3841 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2461, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_3841 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3841 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3841 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3841 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3842 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_3840 ft_BN_3841

theorem fok_BN_3842 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3842 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3840 fok_BN_3841

theorem fxok_BN_3842 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3842 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3840 fxok_BN_3841

@[expose] def ft_BN_3843 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 483, 1024⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_3843 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3843 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3843 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3843 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3844 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_3844 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3844 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3844 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3844 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3845 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_3843 ft_BN_3844

theorem fok_BN_3845 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3845 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3843 fok_BN_3844

theorem fxok_BN_3845 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3845 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3843 fxok_BN_3844

@[expose] def ft_BN_3846 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3842 ft_BN_3845

theorem fok_BN_3846 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3846 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3842 fok_BN_3845

theorem fxok_BN_3846 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3846 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3842 fxok_BN_3845

@[expose] def ft_BN_3847 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_3847 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3847 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3847 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3847 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3848 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_3848 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3848 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3848 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3848 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3849 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2461, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))) .leafOk))

theorem fok_BN_3849 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3849 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3849 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3849 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3850 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2560⟩ ft_BN_3848 ft_BN_3849

theorem fok_BN_3850 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3850 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3848 fok_BN_3849

theorem fxok_BN_3850 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3850 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 1219, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1219, 2560⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3848 fxok_BN_3849

@[expose] def ft_BN_3851 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3847 ft_BN_3850

theorem fok_BN_3851 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3851 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3847 fok_BN_3850

theorem fxok_BN_3851 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3851 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3847 fxok_BN_3850

@[expose] def ft_BN_3852 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_3846 ft_BN_3851

theorem fok_BN_3852 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3852 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3846 fok_BN_3851

theorem fxok_BN_3852 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3852 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3846 fxok_BN_3851

@[expose] def ft_BN_3853 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_3839 ft_BN_3852

theorem fok_BN_3853 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3853 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3839 fok_BN_3852

theorem fxok_BN_3853 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3853 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3839 fxok_BN_3852

@[expose] def ft_BN_3854 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_3854 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3854 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3854 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3854 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3855 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_3855 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3855 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3855 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3855 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3856 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3854 ft_BN_3855

theorem fok_BN_3856 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3856 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3854 fok_BN_3855

theorem fxok_BN_3856 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3856 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3854 fxok_BN_3855

@[expose] def ft_BN_3857 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_3857 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3857 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3857 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3857 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3858 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafEmpty .leafOk)) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_3858 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3858 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3858 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3858 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3859 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 607391, 1280000⟩ .leafOk .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_3859 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3859 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3859 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3859 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3860 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3858 ft_BN_3859

theorem fok_BN_3860 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3860 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3858 fok_BN_3859

theorem fxok_BN_3860 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3860 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3858 fxok_BN_3859

@[expose] def ft_BN_3861 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3857 ft_BN_3860

theorem fok_BN_3861 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3861 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3857 fok_BN_3860

theorem fxok_BN_3861 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3861 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3857 fxok_BN_3860

@[expose] def ft_BN_3862 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_3856 ft_BN_3861

theorem fok_BN_3862 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3862 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3856 fok_BN_3861

theorem fxok_BN_3862 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3862 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3856 fxok_BN_3861

@[expose] def ft_BN_3863 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_3863 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3863 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3863 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3863 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3864 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_3864 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3864 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3864 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3864 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3865 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3863 ft_BN_3864

theorem fok_BN_3865 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3865 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3863 fok_BN_3864

theorem fxok_BN_3865 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3865 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3863 fxok_BN_3864

@[expose] def ft_BN_3866 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_3866 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3866 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3866 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3866 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3867 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_3867 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3867 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3867 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3867 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3868 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_3866 ft_BN_3867

theorem fok_BN_3868 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3868 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3866 fok_BN_3867

theorem fxok_BN_3868 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3868 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3866 fxok_BN_3867

@[expose] def ft_BN_3869 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_3869 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3869 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3869 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3869 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3870 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3868 ft_BN_3869

theorem fok_BN_3870 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3870 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3868 fok_BN_3869

theorem fxok_BN_3870 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3870 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3868 fxok_BN_3869

@[expose] def ft_BN_3871 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3865 ft_BN_3870

theorem fok_BN_3871 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3871 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3865 fok_BN_3870

theorem fxok_BN_3871 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3871 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3865 fxok_BN_3870

@[expose] def ft_BN_3872 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ .leafOk .leafOk)

theorem fok_BN_3872 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3872 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3872 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3872 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3873 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2507, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_3873 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3873 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3873 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3873 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3874 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_3874 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3874 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3874 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3874 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3875 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3873 ft_BN_3874

theorem fok_BN_3875 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3875 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3873 fok_BN_3874

theorem fxok_BN_3875 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3875 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3873 fxok_BN_3874

@[expose] def ft_BN_3876 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_3872 ft_BN_3875

theorem fok_BN_3876 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3876 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3872 fok_BN_3875

theorem fxok_BN_3876 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3876 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3872 fxok_BN_3875

@[expose] def ft_BN_3877 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_3871 ft_BN_3876

theorem fok_BN_3877 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3877 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3871 fok_BN_3876

theorem fxok_BN_3877 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3877 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3871 fxok_BN_3876

@[expose] def ft_BN_3878 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_3862 ft_BN_3877

theorem fok_BN_3878 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3878 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3862 fok_BN_3877

theorem fxok_BN_3878 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3878 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3862 fxok_BN_3877

@[expose] def ft_BN_3879 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_3853 ft_BN_3878

theorem fok_BN_3879 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3879 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3853 fok_BN_3878

theorem fxok_BN_3879 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3879 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3853 fxok_BN_3878

@[expose] def ft_BN_3880 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3880 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3880 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3880 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3880 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3881 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3881 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3881 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3881 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3881 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3882 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 512⟩ .leafEmpty (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)) .leafEmpty)) (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_3882 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3882 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3882 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3882 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3883 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3883 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3883 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3883 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3883 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3884 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_3882 ft_BN_3883

theorem fok_BN_3884 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3884 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3882 fok_BN_3883

theorem fxok_BN_3884 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3884 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3882 fxok_BN_3883

@[expose] def ft_BN_3885 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_3881 ft_BN_3884

theorem fok_BN_3885 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3885 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3881 fok_BN_3884

theorem fxok_BN_3885 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3885 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3881 fxok_BN_3884

@[expose] def ft_BN_3886 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 253, 512⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 15119557, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ .leafEmpty .leafOk) .leafEmpty)))) .leafEmpty)

theorem fok_BN_3886 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3886 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3886 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_3886 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3887 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2507, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 6451641, 25600000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 6451641, 25600000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

theorem fok_BN_3887 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3887 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3887 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3887 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3888 : FiniteInitTree4 :=
  (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafEmpty .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_3888 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3888 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3888 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3888 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3889 : FiniteInitTree4 :=
  (.split 3 ⟨false, 607391, 1280000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2553, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_3889 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3889 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3889 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3889 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3890 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_3888 ft_BN_3889

theorem fok_BN_3890 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3890 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3888 fok_BN_3889

theorem fxok_BN_3890 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3890 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3888 fxok_BN_3889

@[expose] def ft_BN_3891 : FiniteInitTree4 := .split 2 ⟨false, 253, 512⟩ ft_BN_3887 ft_BN_3890

theorem fok_BN_3891 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3891 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3887 fok_BN_3890

theorem fxok_BN_3891 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3891 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 253, 512⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 253, 512⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3887 fxok_BN_3890

@[expose] def ft_BN_3892 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_3892 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3892 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_3892 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3892 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3893 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_3891 ft_BN_3892

theorem fok_BN_3893 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3893 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3891 fok_BN_3892

theorem fxok_BN_3893 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3893 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3891 fxok_BN_3892

@[expose] def ft_BN_3894 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_3886 ft_BN_3893

theorem fok_BN_3894 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3894 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3886 fok_BN_3893

theorem fxok_BN_3894 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3894 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3886 fxok_BN_3893

@[expose] def ft_BN_3895 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_3885 ft_BN_3894

theorem fok_BN_3895 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3895 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3885 fok_BN_3894

theorem fxok_BN_3895 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3895 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3885 fxok_BN_3894

@[expose] def ft_BN_3896 : FiniteInitTree4 := .split 2 ⟨false, 621, 1280⟩ ft_BN_3880 ft_BN_3895

theorem fok_BN_3896 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3896 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3880 fok_BN_3895

theorem fxok_BN_3896 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3896 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 621, 1280⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 621, 1280⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3880 fxok_BN_3895

@[expose] def ft_BN_3897 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_3879 ft_BN_3896

theorem fok_BN_3897 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3897 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3879 fok_BN_3896

theorem fxok_BN_3897 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3897 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3879 fxok_BN_3896

@[expose] def ft_BN_3898 : FiniteInitTree4 := .split 3 ⟨false, 3771737, 8000000⟩ ft_BN_3832 ft_BN_3897

theorem fok_BN_3898 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3898 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_3832 fok_BN_3897

theorem fxok_BN_3898 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_3898 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 299, 640⟩, gu := ⟨false, 161, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_3832 fxok_BN_3897

end BerryEsseen.Data.Finite12To14.Floor12

end
