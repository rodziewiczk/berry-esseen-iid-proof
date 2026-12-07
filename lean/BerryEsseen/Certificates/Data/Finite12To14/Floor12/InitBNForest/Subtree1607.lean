module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 1607. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_1535 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1535 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1535 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1535 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1535 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1536 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk)))

theorem fok_BN_1536 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1536 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1536 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1536 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1537 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1535 ft_BN_1536

theorem fok_BN_1537 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1537 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1535 fok_BN_1536

theorem fxok_BN_1537 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1537 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1535 fxok_BN_1536

@[expose] def ft_BN_1538 : FiniteInitTree4 :=
  (.split 2 ⟨false, 483, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafEmpty .leafOk) .leafEmpty))) (.split 0 ⟨false, 181, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_1538 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1538 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1538 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1538 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1539 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1537 ft_BN_1538

theorem fok_BN_1539 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1539 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1537 fok_BN_1538

theorem fxok_BN_1539 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1539 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1537 fxok_BN_1538

@[expose] def ft_BN_1540 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1540 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1540 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1540 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1540 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1541 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk))))

theorem fok_BN_1541 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1541 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1541 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1541 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1542 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1540 ft_BN_1541

theorem fok_BN_1542 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1542 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1540 fok_BN_1541

theorem fxok_BN_1542 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1542 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1540 fxok_BN_1541

@[expose] def ft_BN_1543 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_1543 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1543 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1543 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1543 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1544 : FiniteInitTree4 :=
  (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk (.split 2 ⟨false, 989, 2560⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_1544 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1544 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1544 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1544 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1545 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1543 ft_BN_1544

theorem fok_BN_1545 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1545 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1543 fok_BN_1544

theorem fxok_BN_1545 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1545 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1543 fxok_BN_1544

@[expose] def ft_BN_1546 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1542 ft_BN_1545

theorem fok_BN_1546 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1546 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1542 fok_BN_1545

theorem fxok_BN_1546 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1546 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1542 fxok_BN_1545

@[expose] def ft_BN_1547 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1539 ft_BN_1546

theorem fok_BN_1547 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1547 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1539 fok_BN_1546

theorem fxok_BN_1547 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1547 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1539 fxok_BN_1546

@[expose] def ft_BN_1548 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1548 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1548 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1548 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1548 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1549 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)))))

theorem fok_BN_1549 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1549 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1549 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1549 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1550 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1550 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1550 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1550 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1550 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1551 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1549 ft_BN_1550

theorem fok_BN_1551 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1551 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1549 fok_BN_1550

theorem fxok_BN_1551 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1551 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1549 fxok_BN_1550

@[expose] def ft_BN_1552 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1548 ft_BN_1551

theorem fok_BN_1552 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1552 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1548 fok_BN_1551

theorem fxok_BN_1552 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1552 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1548 fxok_BN_1551

@[expose] def ft_BN_1553 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 989, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 5222757, 32000000⟩ .leafEmpty (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1553 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1553 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1553 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1553 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1554 : FiniteInitTree4 :=
  (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty .leafOk) .leafEmpty)

theorem fok_BN_1554 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1554 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1554 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1554 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1555 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_1555 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1555 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1555 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1555 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1556 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 14467377, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafEmpty .leafOk) .leafOk))

theorem fok_BN_1556 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1556 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1556 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1556 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1557 : FiniteInitTree4 := .split 2 ⟨false, 989, 2560⟩ ft_BN_1555 ft_BN_1556

theorem fok_BN_1557 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1557 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1555 fok_BN_1556

theorem fxok_BN_1557 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1557 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 989, 2560⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 989, 2560⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1555 fxok_BN_1556

@[expose] def ft_BN_1558 : FiniteInitTree4 := .split 1 ⟨false, 5222757, 32000000⟩ ft_BN_1554 ft_BN_1557

theorem fok_BN_1558 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1558 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1554 fok_BN_1557

theorem fxok_BN_1558 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1558 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1554 fxok_BN_1557

@[expose] def ft_BN_1559 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 10138293, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 989, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)))

theorem fok_BN_1559 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1559 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1559 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1559 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1560 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1558 ft_BN_1559

theorem fok_BN_1560 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1560 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1558 fok_BN_1559

theorem fxok_BN_1560 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1560 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1558 fxok_BN_1559

@[expose] def ft_BN_1561 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1553 ft_BN_1560

theorem fok_BN_1561 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1561 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1553 fok_BN_1560

theorem fxok_BN_1561 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1561 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1553 fxok_BN_1560

@[expose] def ft_BN_1562 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1552 ft_BN_1561

theorem fok_BN_1562 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1562 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1552 fok_BN_1561

theorem fxok_BN_1562 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1562 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1552 fxok_BN_1561

@[expose] def ft_BN_1563 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_1563 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1563 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1563 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1563 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1564 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_1564 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1564 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1564 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1564 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1565 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_1565 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1565 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1565 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1565 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1566 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1564 ft_BN_1565

theorem fok_BN_1566 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1566 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1564 fok_BN_1565

theorem fxok_BN_1566 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1566 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1564 fxok_BN_1565

@[expose] def ft_BN_1567 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1563 ft_BN_1566

theorem fok_BN_1567 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1567 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1563 fok_BN_1566

theorem fxok_BN_1567 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1567 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1563 fxok_BN_1566

@[expose] def ft_BN_1568 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 989, 2560⟩ .leafEmpty .leafOk)))

theorem fok_BN_1568 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1568 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1568 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1568 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1569 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14467377, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 989, 2560⟩ .leafEmpty .leafOk))

theorem fok_BN_1569 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1569 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1569 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ } ft_BN_1569 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1570 : FiniteInitTree4 :=
  (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2906519, 6400000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2906519, 6400000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_1570 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1570 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1570 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1570 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1571 : FiniteInitTree4 :=
  (.split 2 ⟨false, 989, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk))

theorem fok_BN_1571 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1571 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1571 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1571 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1572 : FiniteInitTree4 := .split 1 ⟨false, 5837199, 32000000⟩ ft_BN_1570 ft_BN_1571

theorem fok_BN_1572 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1572 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1570 fok_BN_1571

theorem fxok_BN_1572 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1572 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 5837199, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5837199, 32000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1570 fxok_BN_1571

@[expose] def ft_BN_1573 : FiniteInitTree4 := .split 3 ⟨false, 7249993, 16000000⟩ ft_BN_1569 ft_BN_1572

theorem fok_BN_1573 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1573 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1569 fok_BN_1572

theorem fxok_BN_1573 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1573 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨7249993, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7249993, 16000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1569 fxok_BN_1572

@[expose] def ft_BN_1574 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1568 ft_BN_1573

theorem fok_BN_1574 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1574 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1568 fok_BN_1573

theorem fxok_BN_1574 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1574 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1568 fxok_BN_1573

@[expose] def ft_BN_1575 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1567 ft_BN_1574

theorem fok_BN_1575 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1575 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1567 fok_BN_1574

theorem fxok_BN_1575 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1575 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1567 fxok_BN_1574

@[expose] def ft_BN_1576 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1562 ft_BN_1575

theorem fok_BN_1576 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1576 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1562 fok_BN_1575

theorem fxok_BN_1576 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_1576 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1562 fxok_BN_1575

@[expose] def ft_BN_1577 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk)) (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk)))

theorem fok_BN_1577 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1577 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1577 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1577 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1578 : FiniteInitTree4 :=
  (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 10138293, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_1578 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1578 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1578 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1578 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1579 : FiniteInitTree4 :=
  (.split 2 ⟨false, 943, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk))))

theorem fok_BN_1579 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1579 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1579 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1579 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1580 : FiniteInitTree4 := .split 1 ⟨false, 5222757, 32000000⟩ ft_BN_1578 ft_BN_1579

theorem fok_BN_1580 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1580 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1578 fok_BN_1579

theorem fxok_BN_1580 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1580 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1578 fxok_BN_1579

@[expose] def ft_BN_1581 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_1581 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1581 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1581 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1581 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1582 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_1582 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 943, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1582 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1582 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 943, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1582 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1583 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_1583 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 943, 2560⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1583 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1583 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 943, 2560⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1583 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1584 : FiniteInitTree4 := .split 2 ⟨false, 943, 2560⟩ ft_BN_1582 ft_BN_1583

theorem fok_BN_1584 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1584 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 943, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 943, 2560⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1582 fok_BN_1583

theorem fxok_BN_1584 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1584 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 943, 2560⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 943, 2560⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1582 fxok_BN_1583

@[expose] def ft_BN_1585 : FiniteInitTree4 := .split 1 ⟨false, 5222757, 32000000⟩ ft_BN_1581 ft_BN_1584

theorem fok_BN_1585 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1585 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1581 fok_BN_1584

theorem fxok_BN_1585 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1585 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1581 fxok_BN_1584

@[expose] def ft_BN_1586 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1580 ft_BN_1585

theorem fok_BN_1586 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1586 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1580 fok_BN_1585

theorem fxok_BN_1586 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1586 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1580 fxok_BN_1585

@[expose] def ft_BN_1587 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1577 ft_BN_1586

theorem fok_BN_1587 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1587 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1577 fok_BN_1586

theorem fxok_BN_1587 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1587 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1577 fxok_BN_1586

@[expose] def ft_BN_1588 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1588 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1588 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1588 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1588 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1589 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_1589 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1589 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1589 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1589 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1590 : FiniteInitTree4 :=
  (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk))))

theorem fok_BN_1590 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1590 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1590 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1590 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1591 : FiniteInitTree4 := .split 1 ⟨false, 5222757, 32000000⟩ ft_BN_1589 ft_BN_1590

theorem fok_BN_1591 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1591 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1589 fok_BN_1590

theorem fxok_BN_1591 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1591 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 5222757, 32000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 5222757, 32000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1589 fxok_BN_1590

@[expose] def ft_BN_1592 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5222757, 32000000⟩ .leafOk (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 2150547, 12800000⟩ .leafOk .leafOk) .leafOk) .leafOk)))

theorem fok_BN_1592 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1592 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1592 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1592 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1593 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1591 ft_BN_1592

theorem fok_BN_1593 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1593 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1591 fok_BN_1592

theorem fxok_BN_1593 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1593 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1591 fxok_BN_1592

@[expose] def ft_BN_1594 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1588 ft_BN_1593

theorem fok_BN_1594 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1594 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1588 fok_BN_1593

theorem fxok_BN_1594 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1594 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1588 fxok_BN_1593

@[expose] def ft_BN_1595 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1587 ft_BN_1594

theorem fok_BN_1595 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1595 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1587 fok_BN_1594

theorem fxok_BN_1595 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1595 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1587 fxok_BN_1594

@[expose] def ft_BN_1596 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_1596 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1596 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1596 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1596 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1597 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 943, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)) (.split 2 ⟨false, 943, 2560⟩ .leafEmpty .leafOk)))

theorem fok_BN_1597 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1597 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1597 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1597 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1598 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1596 ft_BN_1597

theorem fok_BN_1598 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1598 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1596 fok_BN_1597

theorem fxok_BN_1598 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1598 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1596 fxok_BN_1597

@[expose] def ft_BN_1599 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk)) (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_1599 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1599 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1599 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1599 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1600 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk)) (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ .leafOk (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14597813, 32000000⟩ (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11981619, 64000000⟩ .leafOk .leafOk)))))

theorem fok_BN_1600 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1600 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1600 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ } ft_BN_1600 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1601 : FiniteInitTree4 :=
  (.split 1 ⟨false, 5837199, 32000000⟩ (.split 2 ⟨false, 989, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ .leafOk (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 367, 320⟩ .leafOk (.split 3 ⟨false, 14663031, 32000000⟩ (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 11367177, 64000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 989, 2560⟩ .leafOk .leafOk))

theorem fok_BN_1601 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1601 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1601 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1601 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1602 : FiniteInitTree4 := .split 3 ⟨false, 7315211, 16000000⟩ ft_BN_1600 ft_BN_1601

theorem fok_BN_1602 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1602 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1600 fok_BN_1601

theorem fxok_BN_1602 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1602 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨7315211, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨7315211, 16000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1600 fxok_BN_1601

@[expose] def ft_BN_1603 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_1599 ft_BN_1602

theorem fok_BN_1603 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1603 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1599 fok_BN_1602

theorem fxok_BN_1603 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1603 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1599 fxok_BN_1602

@[expose] def ft_BN_1604 : FiniteInitTree4 := .split 2 ⟨false, 483, 1280⟩ ft_BN_1598 ft_BN_1603

theorem fok_BN_1604 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1604 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1598 fok_BN_1603

theorem fxok_BN_1604 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1604 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 483, 1280⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 483, 1280⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1598 fxok_BN_1603

@[expose] def ft_BN_1605 : FiniteInitTree4 := .split 1 ⟨false, 2764989, 16000000⟩ ft_BN_1595 ft_BN_1604

theorem fok_BN_1605 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1605 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1595 fok_BN_1604

theorem fxok_BN_1605 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1605 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 2764989, 16000000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2764989, 16000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1595 fxok_BN_1604

@[expose] def ft_BN_1606 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_1576 ft_BN_1605

theorem fok_BN_1606 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1606 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1576 fok_BN_1605

theorem fxok_BN_1606 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1606 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1576 fxok_BN_1605

@[expose] def ft_BN_1607 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_1547 ft_BN_1606

theorem fok_BN_1607 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1607 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1547 fok_BN_1606

theorem fxok_BN_1607 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_1607 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 307221, 1600000⟩, gl := ⟨false, 23, 64⟩, gu := ⟨false, 253, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1547 fxok_BN_1606

end BerryEsseen.Data.Finite12To14.Floor12

end
