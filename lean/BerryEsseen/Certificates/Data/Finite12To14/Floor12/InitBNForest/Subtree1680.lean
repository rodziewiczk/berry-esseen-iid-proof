module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 1680. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_1608 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1608 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1608 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1608 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1608 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1609 : FiniteInitTree4 :=
  (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafEmpty) .leafOk))) (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafEmpty)))))

theorem fok_BN_1609 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1609 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1609 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1609 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1610 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1608 ft_BN_1609

theorem fok_BN_1610 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1610 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1608 fok_BN_1609

theorem fxok_BN_1610 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1610 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1608 fxok_BN_1609

@[expose] def ft_BN_1611 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1611 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1611 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1611 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1611 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1612 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1612 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1612 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1612 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1612 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1613 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk)))

theorem fok_BN_1613 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1613 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1613 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1613 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1614 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1612 ft_BN_1613

theorem fok_BN_1614 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1614 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1612 fok_BN_1613

theorem fxok_BN_1614 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1614 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1612 fxok_BN_1613

@[expose] def ft_BN_1615 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1611 ft_BN_1614

theorem fok_BN_1615 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1615 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1611 fok_BN_1614

theorem fxok_BN_1615 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1615 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1611 fxok_BN_1614

@[expose] def ft_BN_1616 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1610 ft_BN_1615

theorem fok_BN_1616 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1616 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1610 fok_BN_1615

theorem fxok_BN_1616 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1616 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1610 fxok_BN_1615

@[expose] def ft_BN_1617 : FiniteInitTree4 :=
  (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafEmpty .leafOk))) .leafEmpty)))) .leafEmpty)

theorem fok_BN_1617 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1617 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1617 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1617 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1618 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafEmpty) .leafOk))))

theorem fok_BN_1618 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1618 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1618 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1618 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1619 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk))

theorem fok_BN_1619 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1619 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1619 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1619 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1620 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1618 ft_BN_1619

theorem fok_BN_1620 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1620 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1618 fok_BN_1619

theorem fxok_BN_1620 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1620 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1618 fxok_BN_1619

@[expose] def ft_BN_1621 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk))))

theorem fok_BN_1621 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1621 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1621 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1621 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1622 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1622 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1622 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1622 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1622 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1623 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1621 ft_BN_1622

theorem fok_BN_1623 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1623 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1621 fok_BN_1622

theorem fxok_BN_1623 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1623 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1621 fxok_BN_1622

@[expose] def ft_BN_1624 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1624 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1624 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1624 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1624 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1625 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1625 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1625 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1625 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1625 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1626 : FiniteInitTree4 := .split 2 ⟨false, 207, 512⟩ ft_BN_1624 ft_BN_1625

theorem fok_BN_1626 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1626 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1624 fok_BN_1625

theorem fxok_BN_1626 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1626 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1624 fxok_BN_1625

@[expose] def ft_BN_1627 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1627 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1627 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1627 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1627 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1628 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1626 ft_BN_1627

theorem fok_BN_1628 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1628 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1626 fok_BN_1627

theorem fxok_BN_1628 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1628 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1626 fxok_BN_1627

@[expose] def ft_BN_1629 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1623 ft_BN_1628

theorem fok_BN_1629 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1629 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1623 fok_BN_1628

theorem fxok_BN_1629 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1629 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1623 fxok_BN_1628

@[expose] def ft_BN_1630 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1620 ft_BN_1629

theorem fok_BN_1630 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1630 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1620 fok_BN_1629

theorem fxok_BN_1630 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1630 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1620 fxok_BN_1629

@[expose] def ft_BN_1631 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafEmpty) .leafOk)) .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1631 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1631 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1631 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1631 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1632 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1632 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1632 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1632 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1632 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1633 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1633 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1633 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1633 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1633 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1634 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk)))

theorem fok_BN_1634 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1634 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1634 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1634 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1635 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1633 ft_BN_1634

theorem fok_BN_1635 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1635 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1633 fok_BN_1634

theorem fxok_BN_1635 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1635 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1633 fxok_BN_1634

@[expose] def ft_BN_1636 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1632 ft_BN_1635

theorem fok_BN_1636 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1636 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1632 fok_BN_1635

theorem fxok_BN_1636 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1636 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1632 fxok_BN_1635

@[expose] def ft_BN_1637 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty .leafOk) .leafEmpty)

theorem fok_BN_1637 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1637 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1637 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1637 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1638 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1638 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1638 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1638 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1638 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1639 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ (.split 2 ⟨false, 437, 1024⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_1639 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1639 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1639 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1639 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1640 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1638 ft_BN_1639

theorem fok_BN_1640 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1640 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1638 fok_BN_1639

theorem fxok_BN_1640 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1640 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1638 fxok_BN_1639

@[expose] def ft_BN_1641 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1637 ft_BN_1640

theorem fok_BN_1641 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1641 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1637 fok_BN_1640

theorem fxok_BN_1641 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1641 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1637 fxok_BN_1640

@[expose] def ft_BN_1642 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1636 ft_BN_1641

theorem fok_BN_1642 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1642 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1636 fok_BN_1641

theorem fxok_BN_1642 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1642 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1636 fxok_BN_1641

@[expose] def ft_BN_1643 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1631 ft_BN_1642

theorem fok_BN_1643 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1643 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1631 fok_BN_1642

theorem fxok_BN_1643 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1643 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1631 fxok_BN_1642

@[expose] def ft_BN_1644 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1630 ft_BN_1643

theorem fok_BN_1644 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1644 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1630 fok_BN_1643

theorem fxok_BN_1644 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1644 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1630 fxok_BN_1643

@[expose] def ft_BN_1645 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1617 ft_BN_1644

theorem fok_BN_1645 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1645 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1617 fok_BN_1644

theorem fxok_BN_1645 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1645 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1617 fxok_BN_1644

@[expose] def ft_BN_1646 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 207, 512⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk))

theorem fok_BN_1646 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1646 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1646 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1646 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1647 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk))

theorem fok_BN_1647 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1647 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1647 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1647 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1648 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1646 ft_BN_1647

theorem fok_BN_1648 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1648 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1646 fok_BN_1647

theorem fxok_BN_1648 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1648 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1646 fxok_BN_1647

@[expose] def ft_BN_1649 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1649 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1649 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1649 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1649 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1650 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1648 ft_BN_1649

theorem fok_BN_1650 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1650 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1648 fok_BN_1649

theorem fxok_BN_1650 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1650 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1648 fxok_BN_1649

@[expose] def ft_BN_1651 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) (.split 2 ⟨false, 207, 512⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk))) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk)))

theorem fok_BN_1651 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1651 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1651 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1651 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1652 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1652 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1652 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1652 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1652 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1653 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1653 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1653 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1653 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1653 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1654 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1654 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1654 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1654 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1654 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1655 : FiniteInitTree4 := .split 2 ⟨false, 207, 512⟩ ft_BN_1653 ft_BN_1654

theorem fok_BN_1655 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1655 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1653 fok_BN_1654

theorem fxok_BN_1655 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1655 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1653 fxok_BN_1654

@[expose] def ft_BN_1656 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1652 ft_BN_1655

theorem fok_BN_1656 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1656 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1652 fok_BN_1655

theorem fxok_BN_1656 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1656 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1652 fxok_BN_1655

@[expose] def ft_BN_1657 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1657 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1657 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1657 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1657 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1658 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1658 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1658 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1658 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1658 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1659 : FiniteInitTree4 := .split 2 ⟨false, 207, 512⟩ ft_BN_1657 ft_BN_1658

theorem fok_BN_1659 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1659 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1657 fok_BN_1658

theorem fxok_BN_1659 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1659 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1657 fxok_BN_1658

@[expose] def ft_BN_1660 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1660 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1660 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1660 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1660 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1661 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1659 ft_BN_1660

theorem fok_BN_1661 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1661 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1659 fok_BN_1660

theorem fxok_BN_1661 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1661 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1659 fxok_BN_1660

@[expose] def ft_BN_1662 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1656 ft_BN_1661

theorem fok_BN_1662 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1662 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1656 fok_BN_1661

theorem fxok_BN_1662 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1662 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1656 fxok_BN_1661

@[expose] def ft_BN_1663 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1651 ft_BN_1662

theorem fok_BN_1663 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1663 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1651 fok_BN_1662

theorem fxok_BN_1663 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1663 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1651 fxok_BN_1662

@[expose] def ft_BN_1664 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafEmpty .leafOk)))))

theorem fok_BN_1664 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1664 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1664 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1664 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1665 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1665 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1665 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1665 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1665 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1666 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1664 ft_BN_1665

theorem fok_BN_1666 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1666 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1664 fok_BN_1665

theorem fxok_BN_1666 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1666 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1664 fxok_BN_1665

@[expose] def ft_BN_1667 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_1667 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1667 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1667 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1667 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1668 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk (.split 2 ⟨false, 2139, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_1668 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1668 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1668 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1668 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1669 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1669 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1669 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1669 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1669 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1670 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1668 ft_BN_1669

theorem fok_BN_1670 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1670 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1668 fok_BN_1669

theorem fxok_BN_1670 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1670 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1668 fxok_BN_1669

@[expose] def ft_BN_1671 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1667 ft_BN_1670

theorem fok_BN_1671 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1671 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1667 fok_BN_1670

theorem fxok_BN_1671 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1671 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1667 fxok_BN_1670

@[expose] def ft_BN_1672 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))) .leafEmpty)

theorem fok_BN_1672 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1672 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1672 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1672 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1673 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1673 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1673 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1673 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1673 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1674 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1672 ft_BN_1673

theorem fok_BN_1674 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1674 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1672 fok_BN_1673

theorem fxok_BN_1674 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1674 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1672 fxok_BN_1673

@[expose] def ft_BN_1675 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1671 ft_BN_1674

theorem fok_BN_1675 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1675 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1671 fok_BN_1674

theorem fxok_BN_1675 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1675 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1671 fxok_BN_1674

@[expose] def ft_BN_1676 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1666 ft_BN_1675

theorem fok_BN_1676 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1676 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1666 fok_BN_1675

theorem fxok_BN_1676 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1676 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1666 fxok_BN_1675

@[expose] def ft_BN_1677 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1663 ft_BN_1676

theorem fok_BN_1677 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1677 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1663 fok_BN_1676

theorem fxok_BN_1677 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1677 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1663 fxok_BN_1676

@[expose] def ft_BN_1678 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1650 ft_BN_1677

theorem fok_BN_1678 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1678 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1650 fok_BN_1677

theorem fxok_BN_1678 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1678 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1650 fxok_BN_1677

@[expose] def ft_BN_1679 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1645 ft_BN_1678

theorem fok_BN_1679 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1679 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1645 fok_BN_1678

theorem fxok_BN_1679 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1679 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1645 fxok_BN_1678

@[expose] def ft_BN_1680 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1616 ft_BN_1679

theorem fok_BN_1680 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1680 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1616 fok_BN_1679

theorem fxok_BN_1680 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1680 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1616 fxok_BN_1679

end BerryEsseen.Data.Finite12To14.Floor12

end
