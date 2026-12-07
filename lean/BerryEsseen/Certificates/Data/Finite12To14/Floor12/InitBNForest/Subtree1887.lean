module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 1887. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_1809 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 16000000⟩ (.split 2 ⟨false, 483, 1280⟩ .leafEmpty (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ .leafEmpty (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_1809 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1809 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1809 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1809 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1810 : FiniteInitTree4 :=
  (.split 2 ⟨false, 483, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ .leafEmpty (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)) .leafEmpty))))

theorem fok_BN_1810 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1810 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1810 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1810 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1811 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1811 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1811 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1811 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1811 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1812 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_1810 ft_BN_1811

theorem fok_BN_1812 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1812 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1810 fok_BN_1811

theorem fxok_BN_1812 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1812 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1810 fxok_BN_1811

@[expose] def ft_BN_1813 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_1813 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1813 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1813 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1813 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1814 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty))

theorem fok_BN_1814 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1814 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1814 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1814 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1815 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))) .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafOk))

theorem fok_BN_1815 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1815 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1815 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1815 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1816 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1814 ft_BN_1815

theorem fok_BN_1816 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1816 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1814 fok_BN_1815

theorem fxok_BN_1816 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1816 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1814 fxok_BN_1815

@[expose] def ft_BN_1817 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1813 ft_BN_1816

theorem fok_BN_1817 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1817 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1813 fok_BN_1816

theorem fxok_BN_1817 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1817 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1813 fxok_BN_1816

@[expose] def ft_BN_1818 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1818 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1818 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1818 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1818 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1819 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_1817 ft_BN_1818

theorem fok_BN_1819 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1819 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1817 fok_BN_1818

theorem fxok_BN_1819 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1819 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1817 fxok_BN_1818

@[expose] def ft_BN_1820 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1812 ft_BN_1819

theorem fok_BN_1820 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1820 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1812 fok_BN_1819

theorem fxok_BN_1820 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1820 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1812 fxok_BN_1819

@[expose] def ft_BN_1821 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1809 ft_BN_1820

theorem fok_BN_1821 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1821 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1809 fok_BN_1820

theorem fxok_BN_1821 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1821 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1809 fxok_BN_1820

@[expose] def ft_BN_1822 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_1822 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1822 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1822 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1822 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1823 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 1081, 2560⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1823 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1823 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1823 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1823 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1824 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1822 ft_BN_1823

theorem fok_BN_1824 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1824 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1822 fok_BN_1823

theorem fxok_BN_1824 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1824 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1822 fxok_BN_1823

@[expose] def ft_BN_1825 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1825 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1825 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1825 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1825 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1826 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_1824 ft_BN_1825

theorem fok_BN_1826 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1826 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1824 fok_BN_1825

theorem fxok_BN_1826 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1826 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1824 fxok_BN_1825

@[expose] def ft_BN_1827 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1827 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1827 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1827 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1827 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1828 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1828 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1828 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1828 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1828 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1829 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1827 ft_BN_1828

theorem fok_BN_1829 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1829 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1827 fok_BN_1828

theorem fxok_BN_1829 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1829 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1827 fxok_BN_1828

@[expose] def ft_BN_1830 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1830 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1830 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1830 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1830 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1831 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_1829 ft_BN_1830

theorem fok_BN_1831 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1831 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1829 fok_BN_1830

theorem fxok_BN_1831 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1831 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1829 fxok_BN_1830

@[expose] def ft_BN_1832 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1826 ft_BN_1831

theorem fok_BN_1832 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1832 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1826 fok_BN_1831

theorem fxok_BN_1832 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1832 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1826 fxok_BN_1831

@[expose] def ft_BN_1833 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_1833 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1833 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1833 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1833 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1834 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk) .leafEmpty)

theorem fok_BN_1834 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1834 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1834 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1834 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1835 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 207, 512⟩ .leafEmpty .leafOk))

theorem fok_BN_1835 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1835 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1835 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1835 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1836 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1834 ft_BN_1835

theorem fok_BN_1836 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1836 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1834 fok_BN_1835

theorem fxok_BN_1836 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1836 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1834 fxok_BN_1835

@[expose] def ft_BN_1837 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1833 ft_BN_1836

theorem fok_BN_1837 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1837 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1833 fok_BN_1836

theorem fxok_BN_1837 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1837 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1833 fxok_BN_1836

@[expose] def ft_BN_1838 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1838 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1838 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1838 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1838 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1839 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1839 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1839 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1839 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1839 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1840 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_1840 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1840 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1840 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1840 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1841 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14728249, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14728249, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1841 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1841 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1841 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1841 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1842 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1840 ft_BN_1841

theorem fok_BN_1842 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1842 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1840 fok_BN_1841

theorem fxok_BN_1842 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1842 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1840 fxok_BN_1841

@[expose] def ft_BN_1843 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_1839 ft_BN_1842

theorem fok_BN_1843 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1843 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1839 fok_BN_1842

theorem fxok_BN_1843 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ } ft_BN_1843 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1839 fxok_BN_1842

@[expose] def ft_BN_1844 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1844 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1844 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1844 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1844 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1845 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14793467, 32000000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 437, 1024⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1845 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1845 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1845 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1845 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1846 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1844 ft_BN_1845

theorem fok_BN_1846 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1846 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1844 fok_BN_1845

theorem fxok_BN_1846 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1846 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1844 fxok_BN_1845

@[expose] def ft_BN_1847 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1081, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk))

theorem fok_BN_1847 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1847 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1847 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1847 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1848 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_1846 ft_BN_1847

theorem fok_BN_1848 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1848 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1846 fok_BN_1847

theorem fxok_BN_1848 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1848 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1846 fxok_BN_1847

@[expose] def ft_BN_1849 : FiniteInitTree4 := .split 3 ⟨false, 7380429, 16000000⟩ ft_BN_1843 ft_BN_1848

theorem fok_BN_1849 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1849 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1843 fok_BN_1848

theorem fxok_BN_1849 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1849 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨7380429, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7380429, 16000000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1843 fxok_BN_1848

@[expose] def ft_BN_1850 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1838 ft_BN_1849

theorem fok_BN_1850 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1850 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1838 fok_BN_1849

theorem fxok_BN_1850 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1850 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1838 fxok_BN_1849

@[expose] def ft_BN_1851 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1837 ft_BN_1850

theorem fok_BN_1851 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1851 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1837 fok_BN_1850

theorem fxok_BN_1851 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1851 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1837 fxok_BN_1850

@[expose] def ft_BN_1852 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1852 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1852 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1852 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1852 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1853 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_1851 ft_BN_1852

theorem fok_BN_1853 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1853 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1851 fok_BN_1852

theorem fxok_BN_1853 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_1853 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1851 fxok_BN_1852

@[expose] def ft_BN_1854 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 207, 512⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) (.split 2 ⟨false, 207, 512⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 207, 512⟩ .leafOk .leafOk)))

theorem fok_BN_1854 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1854 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1854 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1854 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1855 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1855 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1855 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1855 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1855 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1856 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ (.split 2 ⟨false, 2093, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1856 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1856 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1856 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1856 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1857 : FiniteInitTree4 := .split 2 ⟨false, 207, 512⟩ ft_BN_1855 ft_BN_1856

theorem fok_BN_1857 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1857 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1855 fok_BN_1856

theorem fxok_BN_1857 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1857 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 207, 512⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 207, 512⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1855 fxok_BN_1856

@[expose] def ft_BN_1858 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 512⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk))

theorem fok_BN_1858 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1858 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1858 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1858 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1859 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_1857 ft_BN_1858

theorem fok_BN_1859 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1859 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1857 fok_BN_1858

theorem fxok_BN_1859 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1859 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1857 fxok_BN_1858

@[expose] def ft_BN_1860 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 207, 512⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1860 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1860 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1860 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1860 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1861 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_1859 ft_BN_1860

theorem fok_BN_1861 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1861 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1859 fok_BN_1860

theorem fxok_BN_1861 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1861 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1859 fxok_BN_1860

@[expose] def ft_BN_1862 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1854 ft_BN_1861

theorem fok_BN_1862 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1862 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1854 fok_BN_1861

theorem fxok_BN_1862 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1862 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1854 fxok_BN_1861

@[expose] def ft_BN_1863 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 1081, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1863 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1863 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1863 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1863 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1864 : FiniteInitTree4 :=
  (.split 1 ⟨false, 6451641, 32000000⟩ .leafOk (.split 2 ⟨false, 1081, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1864 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1864 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1864 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1864 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1865 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_1863 ft_BN_1864

theorem fok_BN_1865 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1865 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1863 fok_BN_1864

theorem fxok_BN_1865 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1865 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1863 fxok_BN_1864

@[expose] def ft_BN_1866 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 2139, 5120⟩ .leafOk .leafOk))))

theorem fok_BN_1866 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1866 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1866 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1866 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1867 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 12596061, 64000000⟩ .leafOk (.split 2 ⟨false, 437, 1024⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_1867 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1867 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1867 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1867 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1868 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1866 ft_BN_1867

theorem fok_BN_1868 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1868 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1866 fok_BN_1867

theorem fxok_BN_1868 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1868 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1866 fxok_BN_1867

@[expose] def ft_BN_1869 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1081, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ .leafOk (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1869 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1869 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1869 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1869 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1870 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_1868 ft_BN_1869

theorem fok_BN_1870 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1870 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1868 fok_BN_1869

theorem fxok_BN_1870 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_1870 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1868 fxok_BN_1869

@[expose] def ft_BN_1871 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_1871 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1871 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1871 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1871 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1872 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1872 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1872 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1872 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1872 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1873 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 13210503, 64000000⟩ (.split 2 ⟨false, 437, 1024⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 13210503, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_1873 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1873 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1873 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1873 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1874 : FiniteInitTree4 := .split 2 ⟨false, 1081, 2560⟩ ft_BN_1872 ft_BN_1873

theorem fok_BN_1874 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1874 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1872 fok_BN_1873

theorem fxok_BN_1874 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1874 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 1081, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 1081, 2560⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1872 fxok_BN_1873

@[expose] def ft_BN_1875 : FiniteInitTree4 := .split 1 ⟨false, 6451641, 32000000⟩ ft_BN_1871 ft_BN_1874

theorem fok_BN_1875 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1875 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1871 fok_BN_1874

theorem fxok_BN_1875 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1875 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 6451641, 32000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 6451641, 32000000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1871 fxok_BN_1874

@[expose] def ft_BN_1876 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_1870 ft_BN_1875

theorem fok_BN_1876 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1876 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1870 fok_BN_1875

theorem fxok_BN_1876 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1876 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1870 fxok_BN_1875

@[expose] def ft_BN_1877 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1865 ft_BN_1876

theorem fok_BN_1877 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1877 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1865 fok_BN_1876

theorem fxok_BN_1877 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1877 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1865 fxok_BN_1876

@[expose] def ft_BN_1878 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1862 ft_BN_1877

theorem fok_BN_1878 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1878 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1862 fok_BN_1877

theorem fxok_BN_1878 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1878 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1862 fxok_BN_1877

@[expose] def ft_BN_1879 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_1879 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1879 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1879 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1879 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1880 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7445647, 16000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafEmpty .leafOk) .leafEmpty))

theorem fok_BN_1880 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1880 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1880 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1880 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1881 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7445647, 16000000⟩ (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 7066083, 32000000⟩ (.split 2 ⟨false, 1081, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 2764989, 12800000⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_1881 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1881 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1881 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1881 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1882 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1880 ft_BN_1881

theorem fok_BN_1882 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1882 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1880 fok_BN_1881

theorem fxok_BN_1882 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1882 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1880 fxok_BN_1881

@[expose] def ft_BN_1883 : FiniteInitTree4 := .split 2 ⟨false, 529, 1280⟩ ft_BN_1879 ft_BN_1882

theorem fok_BN_1883 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1883 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1879 fok_BN_1882

theorem fxok_BN_1883 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1883 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 529, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 529, 1280⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1879 fxok_BN_1882

@[expose] def ft_BN_1884 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 16000000⟩ ft_BN_1878 ft_BN_1883

theorem fok_BN_1884 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1884 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1878 fok_BN_1883

theorem fxok_BN_1884 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1884 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 3379431, 16000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 16000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1878 fxok_BN_1883

@[expose] def ft_BN_1885 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_1853 ft_BN_1884

theorem fok_BN_1885 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1885 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1853 fok_BN_1884

theorem fxok_BN_1885 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1885 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1853 fxok_BN_1884

@[expose] def ft_BN_1886 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1832 ft_BN_1885

theorem fok_BN_1886 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1886 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1832 fok_BN_1885

theorem fxok_BN_1886 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1886 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1832 fxok_BN_1885

@[expose] def ft_BN_1887 : FiniteInitTree4 := .split 2 ⟨false, 253, 640⟩ ft_BN_1821 ft_BN_1886

theorem fok_BN_1887 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1887 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1821 fok_BN_1886

theorem fxok_BN_1887 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1887 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1600000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 253, 640⟩, gu := ⟨false, 69, 160⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1821 fxok_BN_1886

end BerryEsseen.Data.Finite12To14.Floor12

end
