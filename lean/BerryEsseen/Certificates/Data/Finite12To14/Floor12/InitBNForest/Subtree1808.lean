module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 1808. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_1728 : FiniteInitTree4 :=
  (.split 2 ⟨false, 483, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk)) .leafOk)) (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk))

theorem fok_BN_1728 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1728 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1728 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1728 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1729 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1729 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1729 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1729 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1729 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1730 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1730 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1730 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1730 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1730 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1731 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1729 ft_BN_1730

theorem fok_BN_1731 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1731 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1729 fok_BN_1730

theorem fxok_BN_1731 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1731 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1729 fxok_BN_1730

@[expose] def ft_BN_1732 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1728 ft_BN_1731

theorem fok_BN_1732 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1732 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1728 fok_BN_1731

theorem fxok_BN_1732 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1732 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1728 fxok_BN_1731

@[expose] def ft_BN_1733 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 483, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 483, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk)))

theorem fok_BN_1733 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1733 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1733 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1733 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1734 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1732 ft_BN_1733

theorem fok_BN_1734 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1734 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1732 fok_BN_1733

theorem fxok_BN_1734 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1734 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1732 fxok_BN_1733

@[expose] def ft_BN_1735 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk .leafOk)) .leafOk)) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1735 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1735 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1735 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1735 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1736 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1736 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1736 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1736 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1736 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1737 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1735 ft_BN_1736

theorem fok_BN_1737 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1737 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1735 fok_BN_1736

theorem fxok_BN_1737 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1737 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1735 fxok_BN_1736

@[expose] def ft_BN_1738 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 943, 2560⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1738 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1738 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1738 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1738 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1739 : FiniteInitTree4 :=
  (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1739 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1739 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1739 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1739 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1740 : FiniteInitTree4 :=
  (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk)

theorem fok_BN_1740 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1740 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1740 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1740 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1741 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1739 ft_BN_1740

theorem fok_BN_1741 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1741 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1739 fok_BN_1740

theorem fxok_BN_1741 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1741 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1739 fxok_BN_1740

@[expose] def ft_BN_1742 : FiniteInitTree4 :=
  (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1742 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1742 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1742 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1742 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1743 : FiniteInitTree4 :=
  (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1743 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1743 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1743 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1743 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1744 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1742 ft_BN_1743

theorem fok_BN_1744 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1744 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1742 fok_BN_1743

theorem fxok_BN_1744 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1744 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1742 fxok_BN_1743

@[expose] def ft_BN_1745 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1741 ft_BN_1744

theorem fok_BN_1745 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1745 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1741 fok_BN_1744

theorem fxok_BN_1745 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1745 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1741 fxok_BN_1744

@[expose] def ft_BN_1746 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1738 ft_BN_1745

theorem fok_BN_1746 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1746 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1738 fok_BN_1745

theorem fxok_BN_1746 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1746 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1738 fxok_BN_1745

@[expose] def ft_BN_1747 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1747 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1747 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1747 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1747 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1748 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1748 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1748 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1748 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1748 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1749 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1749 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1749 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1749 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1749 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1750 : FiniteInitTree4 := .split 2 ⟨false, 989, 2560⟩ ft_BN_1748 ft_BN_1749

theorem fok_BN_1750 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1750 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1748 fok_BN_1749

theorem fxok_BN_1750 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1750 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1748 fxok_BN_1749

@[expose] def ft_BN_1751 : FiniteInitTree4 :=
  (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1751 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1751 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1751 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1751 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1752 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1750 ft_BN_1751

theorem fok_BN_1752 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1752 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1750 fok_BN_1751

theorem fxok_BN_1752 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1752 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1750 fxok_BN_1751

@[expose] def ft_BN_1753 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_1753 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1753 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1753 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1753 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1754 : FiniteInitTree4 :=
  (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1754 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1754 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1754 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1754 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1755 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1753 ft_BN_1754

theorem fok_BN_1755 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1755 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1753 fok_BN_1754

theorem fxok_BN_1755 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1755 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1753 fxok_BN_1754

@[expose] def ft_BN_1756 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1752 ft_BN_1755

theorem fok_BN_1756 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1756 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1752 fok_BN_1755

theorem fxok_BN_1756 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1756 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1752 fxok_BN_1755

@[expose] def ft_BN_1757 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1747 ft_BN_1756

theorem fok_BN_1757 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1757 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1747 fok_BN_1756

theorem fxok_BN_1757 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1757 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1747 fxok_BN_1756

@[expose] def ft_BN_1758 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1746 ft_BN_1757

theorem fok_BN_1758 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1758 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1746 fok_BN_1757

theorem fxok_BN_1758 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1758 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1746 fxok_BN_1757

@[expose] def ft_BN_1759 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1737 ft_BN_1758

theorem fok_BN_1759 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1759 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1737 fok_BN_1758

theorem fxok_BN_1759 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1759 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1737 fxok_BN_1758

@[expose] def ft_BN_1760 : FiniteInitTree4 :=
  (.split 2 ⟨false, 483, 1280⟩ (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk)) .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk))))

theorem fok_BN_1760 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1760 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1760 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1760 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1761 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1761 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1761 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1761 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1761 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1762 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1762 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1762 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1762 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1762 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1763 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1761 ft_BN_1762

theorem fok_BN_1763 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1763 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1761 fok_BN_1762

theorem fxok_BN_1763 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1763 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1761 fxok_BN_1762

@[expose] def ft_BN_1764 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1760 ft_BN_1763

theorem fok_BN_1764 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1764 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1760 fok_BN_1763

theorem fxok_BN_1764 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1764 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1760 fxok_BN_1763

@[expose] def ft_BN_1765 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1759 ft_BN_1764

theorem fok_BN_1765 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1765 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1759 fok_BN_1764

theorem fxok_BN_1765 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1765 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1759 fxok_BN_1764

@[expose] def ft_BN_1766 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1734 ft_BN_1765

theorem fok_BN_1766 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1766 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1734 fok_BN_1765

theorem fxok_BN_1766 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1766 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1734 fxok_BN_1765

@[expose] def ft_BN_1767 : FiniteInitTree4 :=
  (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7380429, 16000000⟩ .leafOk (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_1767 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1767 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1767 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1767 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1768 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk))))

theorem fok_BN_1768 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1768 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1768 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1768 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1769 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1769 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1769 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1769 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1769 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1770 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1768 ft_BN_1769

theorem fok_BN_1770 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1770 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1768 fok_BN_1769

theorem fxok_BN_1770 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1770 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1768 fxok_BN_1769

@[expose] def ft_BN_1771 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1767 ft_BN_1770

theorem fok_BN_1771 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1771 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1767 fok_BN_1770

theorem fxok_BN_1771 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1771 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1767 fxok_BN_1770

@[expose] def ft_BN_1772 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2764989, 16000000⟩ (.split 2 ⟨false, 529, 1280⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1772 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1772 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1772 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1772 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1773 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1771 ft_BN_1772

theorem fok_BN_1773 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1773 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1771 fok_BN_1772

theorem fxok_BN_1773 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1773 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1771 fxok_BN_1772

@[expose] def ft_BN_1774 : FiniteInitTree4 :=
  (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_1774 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1774 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1774 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1774 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1775 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk))

theorem fok_BN_1775 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1775 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1775 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1775 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1776 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1776 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1776 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1776 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1776 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1777 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1775 ft_BN_1776

theorem fok_BN_1777 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1777 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1775 fok_BN_1776

theorem fxok_BN_1777 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1777 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1775 fxok_BN_1776

@[expose] def ft_BN_1778 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) .leafOk)) .leafOk)

theorem fok_BN_1778 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1778 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1778 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1778 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1779 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1779 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1779 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1779 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1779 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1780 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1778 ft_BN_1779

theorem fok_BN_1780 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1780 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1778 fok_BN_1779

theorem fxok_BN_1780 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1780 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1778 fxok_BN_1779

@[expose] def ft_BN_1781 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_1781 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1781 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1781 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1781 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1782 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1782 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1782 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1782 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1782 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1783 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1783 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1783 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1783 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1783 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1784 : FiniteInitTree4 := .split 2 ⟨false, 207, 512⟩ ft_BN_1782 ft_BN_1783

theorem fok_BN_1784 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1784 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1782 fok_BN_1783

theorem fxok_BN_1784 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1784 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1782 fxok_BN_1783

@[expose] def ft_BN_1785 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1781 ft_BN_1784

theorem fok_BN_1785 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1785 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1781 fok_BN_1784

theorem fxok_BN_1785 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1785 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1781 fxok_BN_1784

@[expose] def ft_BN_1786 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1780 ft_BN_1785

theorem fok_BN_1786 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1786 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1780 fok_BN_1785

theorem fxok_BN_1786 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1786 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1780 fxok_BN_1785

@[expose] def ft_BN_1787 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1777 ft_BN_1786

theorem fok_BN_1787 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1787 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1777 fok_BN_1786

theorem fxok_BN_1787 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1787 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1777 fxok_BN_1786

@[expose] def ft_BN_1788 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1788 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1788 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1788 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1788 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1789 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_1789 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1789 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1789 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1789 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1790 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1788 ft_BN_1789

theorem fok_BN_1790 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1790 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1788 fok_BN_1789

theorem fxok_BN_1790 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1790 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1788 fxok_BN_1789

@[expose] def ft_BN_1791 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_1791 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1791 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1791 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1791 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1792 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1792 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1792 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1792 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1792 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1793 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ (.split 2 ⟨false, 437, 1024⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk (.split 2 ⟨false, 437, 1024⟩ .leafOk .leafOk))))

theorem fok_BN_1793 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1793 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1793 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1793 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1794 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1792 ft_BN_1793

theorem fok_BN_1794 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1794 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1792 fok_BN_1793

theorem fxok_BN_1794 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1794 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1792 fxok_BN_1793

@[expose] def ft_BN_1795 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1791 ft_BN_1794

theorem fok_BN_1795 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1795 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1791 fok_BN_1794

theorem fxok_BN_1795 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1795 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1791 fxok_BN_1794

@[expose] def ft_BN_1796 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk (.split 2 ⟨false, 2139, 5120⟩ .leafOk .leafOk)) .leafOk)) .leafOk))

theorem fok_BN_1796 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1796 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1796 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1796 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1797 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1795 ft_BN_1796

theorem fok_BN_1797 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1797 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1795 fok_BN_1796

theorem fxok_BN_1797 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1797 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1795 fxok_BN_1796

@[expose] def ft_BN_1798 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1790 ft_BN_1797

theorem fok_BN_1798 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1798 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1790 fok_BN_1797

theorem fxok_BN_1798 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1798 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1790 fxok_BN_1797

@[expose] def ft_BN_1799 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1787 ft_BN_1798

theorem fok_BN_1799 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1799 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1787 fok_BN_1798

theorem fxok_BN_1799 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1799 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1787 fxok_BN_1798

@[expose] def ft_BN_1800 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1774 ft_BN_1799

theorem fok_BN_1800 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1800 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1774 fok_BN_1799

theorem fxok_BN_1800 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1800 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1774 fxok_BN_1799

@[expose] def ft_BN_1801 : FiniteInitTree4 :=
  (.split 2 ⟨false, 529, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_1801 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1801 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1801 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1801 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1802 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk))))

theorem fok_BN_1802 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1802 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1802 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1802 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1803 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1803 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1803 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1803 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1803 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1804 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1802 ft_BN_1803

theorem fok_BN_1804 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1804 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1802 fok_BN_1803

theorem fxok_BN_1804 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1804 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1802 fxok_BN_1803

@[expose] def ft_BN_1805 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1801 ft_BN_1804

theorem fok_BN_1805 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1805 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1801 fok_BN_1804

theorem fxok_BN_1805 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1805 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1801 fxok_BN_1804

@[expose] def ft_BN_1806 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1800 ft_BN_1805

theorem fok_BN_1806 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1806 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1800 fok_BN_1805

theorem fxok_BN_1806 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1806 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1800 fxok_BN_1805

@[expose] def ft_BN_1807 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1773 ft_BN_1806

theorem fok_BN_1807 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1807 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1773 fok_BN_1806

theorem fxok_BN_1807 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1807 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1773 fxok_BN_1806

@[expose] def ft_BN_1808 : FiniteInitTree4 := .split 2 ⟨false, 253, 640⟩ ft_BN_1766 ft_BN_1807

theorem fok_BN_1808 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1808 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1766 fok_BN_1807

theorem fxok_BN_1808 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1808 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1766 fxok_BN_1807

end BerryEsseen.Data.Finite12To14.Floor12

end
