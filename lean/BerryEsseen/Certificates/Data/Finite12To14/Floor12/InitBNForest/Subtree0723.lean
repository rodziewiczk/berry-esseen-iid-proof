module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 723. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_673 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafOk (.split 0 ⟨false, 177, 160⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_673 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_673 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_673 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_673 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_674 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 207, 1280⟩ (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafOk (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_674 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_674 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_674 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_674 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_675 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_673 ft_BN_674

theorem fok_BN_675 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_675 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_673 fok_BN_674

theorem fxok_BN_675 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_675 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_673 fxok_BN_674

@[expose] def ft_BN_676 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 177, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafEmpty)) .leafOk) (.split 0 ⟨false, 177, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty .leafOk))))

theorem fok_BN_676 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_676 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_676 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_676 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_677 : FiniteInitTree4 :=
  (.split 2 ⟨false, 253, 1280⟩ .leafEmpty (.split 0 ⟨false, 177, 160⟩ .leafEmpty .leafOk))

theorem fok_BN_677 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_677 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_677 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_677 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_678 : FiniteInitTree4 := .split 1 ⟨false, 307221, 3200000⟩ ft_BN_676 ft_BN_677

theorem fok_BN_678 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_678 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_676 fok_BN_677

theorem fxok_BN_678 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_678 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_676 fxok_BN_677

@[expose] def ft_BN_679 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk (.split 0 ⟨false, 177, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk)) (.split 2 ⟨false, 253, 1280⟩ .leafOk (.split 0 ⟨false, 177, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty) .leafOk))))

theorem fok_BN_679 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_679 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_679 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_679 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_680 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_678 ft_BN_679

theorem fok_BN_680 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_680 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_678 fok_BN_679

theorem fxok_BN_680 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_680 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_678 fxok_BN_679

@[expose] def ft_BN_681 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 179, 160⟩ .leafEmpty .leafOk) .leafOk))

theorem fok_BN_681 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_681 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_681 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_681 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_682 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 179, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty))) .leafOk))

theorem fok_BN_682 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_682 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_682 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_682 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_683 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_681 ft_BN_682

theorem fok_BN_683 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_683 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_681 fok_BN_682

theorem fxok_BN_683 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_683 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_681 fxok_BN_682

@[expose] def ft_BN_684 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_680 ft_BN_683

theorem fok_BN_684 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_684 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_680 fok_BN_683

theorem fxok_BN_684 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_684 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_680 fxok_BN_683

@[expose] def ft_BN_685 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_675 ft_BN_684

theorem fok_BN_685 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_685 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_675 fok_BN_684

theorem fxok_BN_685 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_685 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_675 fxok_BN_684

@[expose] def ft_BN_686 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_686 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_686 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_686 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_686 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_687 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_685 ft_BN_686

theorem fok_BN_687 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_687 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_685 fok_BN_686

theorem fxok_BN_687 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_687 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_685 fxok_BN_686

@[expose] def ft_BN_688 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 207, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)))

theorem fok_BN_688 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_688 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_688 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_688 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_689 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk))))

theorem fok_BN_689 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_689 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_689 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_689 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_690 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_688 ft_BN_689

theorem fok_BN_690 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_690 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_688 fok_BN_689

theorem fxok_BN_690 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_690 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_688 fxok_BN_689

@[expose] def ft_BN_691 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 3706519, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_691 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_691 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_691 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_691 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_692 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_690 ft_BN_691

theorem fok_BN_692 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_692 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_690 fok_BN_691

theorem fxok_BN_692 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_692 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_690 fxok_BN_691

@[expose] def ft_BN_693 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_687 ft_BN_692

theorem fok_BN_693 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_693 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_687 fok_BN_692

theorem fxok_BN_693 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_693 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_687 fxok_BN_692

@[expose] def ft_BN_694 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 181, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk))))

theorem fok_BN_694 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_694 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_694 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_694 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_695 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_695 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_695 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_695 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_695 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_696 : FiniteInitTree4 := .split 1 ⟨false, 307221, 3200000⟩ ft_BN_694 ft_BN_695

theorem fok_BN_696 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_696 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_694 fok_BN_695

theorem fxok_BN_696 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_696 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_694 fxok_BN_695

@[expose] def ft_BN_697 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 207, 1280⟩ .leafEmpty .leafOk))

theorem fok_BN_697 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_697 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_697 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_697 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_698 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_696 ft_BN_697

theorem fok_BN_698 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_698 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_696 fok_BN_697

theorem fxok_BN_698 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_698 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_696 fxok_BN_697

@[expose] def ft_BN_699 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_699 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 207, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_699 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_699 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 207, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_699 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_700 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2764989, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_700 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 207, 1280⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_700 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_700 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 207, 1280⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_700 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_701 : FiniteInitTree4 := .split 2 ⟨false, 207, 1280⟩ ft_BN_699 ft_BN_700

theorem fok_BN_701 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_701 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 207, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 207, 1280⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_699 fok_BN_700

theorem fxok_BN_701 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_701 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 207, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 207, 1280⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_699 fxok_BN_700

@[expose] def ft_BN_702 : FiniteInitTree4 :=
  (.split 2 ⟨false, 207, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_702 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_702 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_702 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_702 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_703 : FiniteInitTree4 := .split 1 ⟨false, 307221, 3200000⟩ ft_BN_701 ft_BN_702

theorem fok_BN_703 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_703 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_701 fok_BN_702

theorem fxok_BN_703 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_703 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 3200000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 3200000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_701 fxok_BN_702

@[expose] def ft_BN_704 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 207, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk)) (.split 2 ⟨false, 207, 1280⟩ .leafOk (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_704 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_704 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_704 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_704 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_705 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_703 ft_BN_704

theorem fok_BN_705 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_705 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_703 fok_BN_704

theorem fxok_BN_705 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_705 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_703 fxok_BN_704

@[expose] def ft_BN_706 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_698 ft_BN_705

theorem fok_BN_706 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_706 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_698 fok_BN_705

theorem fxok_BN_706 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_706 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_698 fxok_BN_705

@[expose] def ft_BN_707 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty)) .leafOk) .leafOk))

theorem fok_BN_707 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_707 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_707 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_707 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_708 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafEmpty)) .leafOk) .leafOk))

theorem fok_BN_708 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_708 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_708 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_708 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_709 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_707 ft_BN_708

theorem fok_BN_709 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_709 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_707 fok_BN_708

theorem fxok_BN_709 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_709 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_707 fxok_BN_708

@[expose] def ft_BN_710 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ .leafOk (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk))))) (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk)))

theorem fok_BN_710 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_710 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_710 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_710 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_711 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_709 ft_BN_710

theorem fok_BN_711 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_711 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_709 fok_BN_710

theorem fxok_BN_711 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_711 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_709 fxok_BN_710

@[expose] def ft_BN_712 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_706 ft_BN_711

theorem fok_BN_712 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_712 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_706 fok_BN_711

theorem fxok_BN_712 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_712 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_706 fxok_BN_711

@[expose] def ft_BN_713 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 3641301, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk)) .leafEmpty))))

theorem fok_BN_713 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_713 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_713 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_713 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_714 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_712 ft_BN_713

theorem fok_BN_714 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_714 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_712 fok_BN_713

theorem fxok_BN_714 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_714 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_712 fxok_BN_713

@[expose] def ft_BN_715 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 207, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ .leafOk .leafOk))) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 207, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)))

theorem fok_BN_715 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_715 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_715 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_715 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_716 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)))

theorem fok_BN_716 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_716 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_716 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_716 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_717 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_715 ft_BN_716

theorem fok_BN_717 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_717 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_715 fok_BN_716

theorem fxok_BN_717 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_717 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_715 fxok_BN_716

@[expose] def ft_BN_718 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_718 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_718 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_718 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_718 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_719 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_719 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_719 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_719 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_719 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_720 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_718 ft_BN_719

theorem fok_BN_720 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_720 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_718 fok_BN_719

theorem fxok_BN_720 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_720 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_718 fxok_BN_719

@[expose] def ft_BN_721 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_717 ft_BN_720

theorem fok_BN_721 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_721 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_717 fok_BN_720

theorem fxok_BN_721 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_721 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_717 fxok_BN_720

@[expose] def ft_BN_722 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_714 ft_BN_721

theorem fok_BN_722 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_722 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_714 fok_BN_721

theorem fxok_BN_722 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_722 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_714 fxok_BN_721

@[expose] def ft_BN_723 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_693 ft_BN_722

theorem fok_BN_723 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_723 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_693 fok_BN_722

theorem fxok_BN_723 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_723 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_693 fxok_BN_722

end BerryEsseen.Data.Finite12To14.Floor12

end
