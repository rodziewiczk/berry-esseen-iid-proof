module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 649. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_587 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7119557, 16000000⟩ .leafOk (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk)))))

theorem fok_BN_587 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_587 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_587 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_587 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_588 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ .leafOk .leafOk) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_588 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_588 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_588 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_588 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_589 : FiniteInitTree4 := .split 3 ⟨false, 3576083, 8000000⟩ ft_BN_587 ft_BN_588

theorem fok_BN_589 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_589 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_587 fok_BN_588

theorem fxok_BN_589 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_589 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_587 fxok_BN_588

@[expose] def ft_BN_590 : FiniteInitTree4 :=
  (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty (.split 2 ⟨false, 115, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty (.split 2 ⟨false, 115, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk))) .leafOk)

theorem fok_BN_590 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_590 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_590 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_590 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_591 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 32000000⟩ (.split 2 ⟨false, 115, 512⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_591 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_591 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_591 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_591 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_592 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 32000000⟩ (.split 2 ⟨false, 621, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 621, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_592 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_592 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_592 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_592 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_593 : FiniteInitTree4 := .split 2 ⟨false, 299, 1280⟩ ft_BN_591 ft_BN_592

theorem fok_BN_593 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_593 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_591 fok_BN_592

theorem fxok_BN_593 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_593 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_591 fxok_BN_592

@[expose] def ft_BN_594 : FiniteInitTree4 := .split 1 ⟨false, 307221, 3200000⟩ ft_BN_590 ft_BN_593

theorem fok_BN_594 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_594 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_590 fok_BN_593

theorem fxok_BN_594 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_594 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_590 fxok_BN_593

@[expose] def ft_BN_595 : FiniteInitTree4 :=
  (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 287391, 640000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 287391, 640000⟩ .leafOk .leafOk)))

theorem fok_BN_595 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_595 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_595 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_595 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_596 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk (.split 2 ⟨false, 115, 512⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_596 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_596 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_596 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_596 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_597 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk (.split 2 ⟨false, 621, 2560⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_597 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_597 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_597 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_597 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_598 : FiniteInitTree4 := .split 2 ⟨false, 299, 1280⟩ ft_BN_596 ft_BN_597

theorem fok_BN_598 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_598 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_596 fok_BN_597

theorem fxok_BN_598 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_598 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_596 fxok_BN_597

@[expose] def ft_BN_599 : FiniteInitTree4 := .split 1 ⟨false, 307221, 3200000⟩ ft_BN_595 ft_BN_598

theorem fok_BN_599 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_599 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_595 fok_BN_598

theorem fxok_BN_599 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_599 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_595 fxok_BN_598

@[expose] def ft_BN_600 : FiniteInitTree4 := .split 3 ⟨false, 3576083, 8000000⟩ ft_BN_594 ft_BN_599

theorem fok_BN_600 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_600 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_594 fok_BN_599

theorem fxok_BN_600 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_600 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_594 fxok_BN_599

@[expose] def ft_BN_601 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_589 ft_BN_600

theorem fok_BN_601 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_601 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_589 fok_BN_600

theorem fxok_BN_601 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_601 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_589 fxok_BN_600

@[expose] def ft_BN_602 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_602 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_602 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_602 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_602 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_603 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ .leafOk .leafOk) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty .leafOk) .leafOk)) (.split 0 ⟨false, 181, 160⟩ .leafEmpty .leafOk)))

theorem fok_BN_603 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_603 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_603 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_603 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_604 : FiniteInitTree4 := .split 3 ⟨false, 3576083, 8000000⟩ ft_BN_602 ft_BN_603

theorem fok_BN_604 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_604 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_602 fok_BN_603

theorem fxok_BN_604 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_604 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_602 fxok_BN_603

@[expose] def ft_BN_605 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_605 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_605 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_605 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_605 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_606 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty (.split 2 ⟨false, 667, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2841301, 6400000⟩ (.split 1 ⟨false, 7066083, 64000000⟩ .leafEmpty .leafOk) .leafOk)))) (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty .leafOk))

theorem fok_BN_606 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_606 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_606 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_606 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_607 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty (.split 2 ⟨false, 667, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2841301, 6400000⟩ .leafOk .leafOk) .leafOk))) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_607 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_607 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_607 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_607 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_608 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_606 ft_BN_607

theorem fok_BN_608 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_608 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_606 fok_BN_607

theorem fxok_BN_608 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_608 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_606 fxok_BN_607

@[expose] def ft_BN_609 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafEmpty))))

theorem fok_BN_609 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_609 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_609 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_609 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_610 : FiniteInitTree4 := .split 2 ⟨false, 69, 256⟩ ft_BN_608 ft_BN_609

theorem fok_BN_610 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_610 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_608 fok_BN_609

theorem fxok_BN_610 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_610 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_608 fxok_BN_609

@[expose] def ft_BN_611 : FiniteInitTree4 := .split 1 ⟨false, 307221, 3200000⟩ ft_BN_605 ft_BN_610

theorem fok_BN_611 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_611 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_605 fok_BN_610

theorem fxok_BN_611 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_611 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_605 fxok_BN_610

@[expose] def ft_BN_612 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk)) .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk)))

theorem fok_BN_612 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_612 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_612 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_612 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_613 : FiniteInitTree4 := .split 3 ⟨false, 3576083, 8000000⟩ ft_BN_611 ft_BN_612

theorem fok_BN_613 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_613 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_611 fok_BN_612

theorem fxok_BN_613 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_613 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_611 fxok_BN_612

@[expose] def ft_BN_614 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_604 ft_BN_613

theorem fok_BN_614 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_614 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_604 fok_BN_613

theorem fxok_BN_614 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_614 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_604 fxok_BN_613

@[expose] def ft_BN_615 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_601 ft_BN_614

theorem fok_BN_615 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_615 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_601 fok_BN_614

theorem fxok_BN_615 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_615 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_601 fxok_BN_614

@[expose] def ft_BN_616 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3576083, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafEmpty (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ .leafEmpty (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_616 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_616 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_616 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_616 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_617 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7119557, 16000000⟩ .leafEmpty (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 621, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_617 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_617 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_617 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_617 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_618 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 287391, 640000⟩ .leafEmpty (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 115, 512⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_618 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_618 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_618 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_618 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_619 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 621, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 621, 2560⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_619 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_619 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_619 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_619 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_620 : FiniteInitTree4 := .split 2 ⟨false, 299, 1280⟩ ft_BN_618 ft_BN_619

theorem fok_BN_620 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_620 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_618 fok_BN_619

theorem fxok_BN_620 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_620 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_618 fxok_BN_619

@[expose] def ft_BN_621 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_621 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_621 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_621 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_621 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_622 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_620 ft_BN_621

theorem fok_BN_622 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_622 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_620 fok_BN_621

theorem fxok_BN_622 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_622 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_620 fxok_BN_621

@[expose] def ft_BN_623 : FiniteInitTree4 := .split 3 ⟨false, 3576083, 8000000⟩ ft_BN_617 ft_BN_622

theorem fok_BN_623 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_623 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_617 fok_BN_622

theorem fxok_BN_623 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_623 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_617 fxok_BN_622

@[expose] def ft_BN_624 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_616 ft_BN_623

theorem fok_BN_624 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_624 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_616 fok_BN_623

theorem fxok_BN_624 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_624 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_616 fxok_BN_623

@[expose] def ft_BN_625 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7119557, 16000000⟩ .leafEmpty (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7119557, 16000000⟩ .leafEmpty (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_625 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_625 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_625 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_625 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_626 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ .leafOk (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk))))

theorem fok_BN_626 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_626 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_626 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_626 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_627 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_627 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_627 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_627 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_627 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_628 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_626 ft_BN_627

theorem fok_BN_628 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_628 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_626 fok_BN_627

theorem fxok_BN_628 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_628 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_626 fxok_BN_627

@[expose] def ft_BN_629 : FiniteInitTree4 := .split 3 ⟨false, 3576083, 8000000⟩ ft_BN_625 ft_BN_628

theorem fok_BN_629 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_629 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_625 fok_BN_628

theorem fxok_BN_629 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_629 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_625 fxok_BN_628

@[expose] def ft_BN_630 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 667, 2560⟩ .leafEmpty .leafOk))))

theorem fok_BN_630 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_630 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_630 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_630 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_631 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7119557, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk))

theorem fok_BN_631 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_631 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_631 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_631 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_632 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 713, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2841301, 6400000⟩ (.split 1 ⟨false, 8294967, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2841301, 6400000⟩ (.split 1 ⟨false, 8294967, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 2841301, 6400000⟩ (.split 1 ⟨false, 8294967, 64000000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_632 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨7119557, 16000000⟩ } ft_BN_632 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_632 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨7119557, 16000000⟩ } ft_BN_632 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_633 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk))

theorem fok_BN_633 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨7119557, 16000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_633 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_633 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨7119557, 16000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_633 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_634 : FiniteInitTree4 := .split 3 ⟨false, 7119557, 16000000⟩ ft_BN_632 ft_BN_633

theorem fok_BN_634 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_634 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨7119557, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨7119557, 16000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_632 fok_BN_633

theorem fxok_BN_634 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_634 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨7119557, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨7119557, 16000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_632 fxok_BN_633

@[expose] def ft_BN_635 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_631 ft_BN_634

theorem fok_BN_635 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_635 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_631 fok_BN_634

theorem fxok_BN_635 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_635 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_631 fxok_BN_634

@[expose] def ft_BN_636 : FiniteInitTree4 := .split 2 ⟨false, 69, 256⟩ ft_BN_630 ft_BN_635

theorem fok_BN_636 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_636 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_630 fok_BN_635

theorem fxok_BN_636 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_636 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_630 fxok_BN_635

@[expose] def ft_BN_637 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_637 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_637 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_637 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_637 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_638 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_636 ft_BN_637

theorem fok_BN_638 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_638 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_636 fok_BN_637

theorem fxok_BN_638 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ } ft_BN_638 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_636 fxok_BN_637

@[expose] def ft_BN_639 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_639 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_639 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_639 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_639 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_640 : FiniteInitTree4 :=
  (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_640 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_640 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_640 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_640 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_641 : FiniteInitTree4 :=
  (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3993873, 32000000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_641 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_641 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_641 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_641 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_642 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_640 ft_BN_641

theorem fok_BN_642 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_642 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_640 fok_BN_641

theorem fxok_BN_642 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_642 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_640 fxok_BN_641

@[expose] def ft_BN_643 : FiniteInitTree4 := .split 2 ⟨false, 69, 256⟩ ft_BN_639 ft_BN_642

theorem fok_BN_643 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_643 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_639 fok_BN_642

theorem fxok_BN_643 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_643 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_639 fxok_BN_642

@[expose] def ft_BN_644 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 256⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 287391, 640000⟩ .leafEmpty (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 287391, 640000⟩ (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_644 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_644 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_644 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_644 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_645 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_643 ft_BN_644

theorem fok_BN_645 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_645 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_643 fok_BN_644

theorem fxok_BN_645 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_645 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_643 fxok_BN_644

@[expose] def ft_BN_646 : FiniteInitTree4 := .split 3 ⟨false, 3576083, 8000000⟩ ft_BN_638 ft_BN_645

theorem fok_BN_646 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_646 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_638 fok_BN_645

theorem fxok_BN_646 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_646 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨3576083, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3576083, 8000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_638 fxok_BN_645

@[expose] def ft_BN_647 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_629 ft_BN_646

theorem fok_BN_647 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_647 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_629 fok_BN_646

theorem fxok_BN_647 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_647 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_629 fxok_BN_646

@[expose] def ft_BN_648 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_624 ft_BN_647

theorem fok_BN_648 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_648 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_624 fok_BN_647

theorem fxok_BN_648 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_648 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_624 fxok_BN_647

@[expose] def ft_BN_649 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_615 ft_BN_648

theorem fok_BN_649 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_649 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_615 fok_BN_648

theorem fxok_BN_649 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_649 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_615 fxok_BN_648

end BerryEsseen.Data.Finite12To14.Floor12

end
