module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 796. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_724 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)))

theorem fok_BN_724 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_724 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_724 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_724 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_725 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 2 ⟨false, 69, 256⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk)))

theorem fok_BN_725 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_725 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_725 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_725 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_726 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_724 ft_BN_725

theorem fok_BN_726 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_726 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_724 fok_BN_725

theorem fxok_BN_726 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_726 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_724 fxok_BN_725

@[expose] def ft_BN_727 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_727 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_727 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_727 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_727 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_728 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty))

theorem fok_BN_728 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_728 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_728 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_728 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_729 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 179, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 256⟩ .leafEmpty .leafOk)))

theorem fok_BN_729 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_729 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_729 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_729 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_730 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_728 ft_BN_729

theorem fok_BN_730 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_730 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_728 fok_BN_729

theorem fxok_BN_730 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_730 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_728 fxok_BN_729

@[expose] def ft_BN_731 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_727 ft_BN_730

theorem fok_BN_731 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_731 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_727 fok_BN_730

theorem fxok_BN_731 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_731 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_727 fxok_BN_730

@[expose] def ft_BN_732 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_726 ft_BN_731

theorem fok_BN_732 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_732 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_726 fok_BN_731

theorem fxok_BN_732 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_732 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_726 fxok_BN_731

@[expose] def ft_BN_733 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 3 ⟨false, 3706519, 8000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_733 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_733 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_733 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_733 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_734 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_734 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_734 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_734 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_734 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_735 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 69, 256⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_735 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_735 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_735 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_735 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_736 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_734 ft_BN_735

theorem fok_BN_736 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_736 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_734 fok_BN_735

theorem fxok_BN_736 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_736 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_734 fxok_BN_735

@[expose] def ft_BN_737 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_733 ft_BN_736

theorem fok_BN_737 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_737 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_733 fok_BN_736

theorem fxok_BN_737 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_737 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_733 fxok_BN_736

@[expose] def ft_BN_738 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_732 ft_BN_737

theorem fok_BN_738 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_738 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_732 fok_BN_737

theorem fxok_BN_738 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_738 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_732 fxok_BN_737

@[expose] def ft_BN_739 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk))

theorem fok_BN_739 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_739 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_739 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_739 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_740 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ .leafOk (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk)))))

theorem fok_BN_740 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_740 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_740 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_740 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_741 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk))

theorem fok_BN_741 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_741 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_741 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_741 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_742 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_740 ft_BN_741

theorem fok_BN_742 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_742 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_740 fok_BN_741

theorem fxok_BN_742 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_742 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_740 fxok_BN_741

@[expose] def ft_BN_743 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_739 ft_BN_742

theorem fok_BN_743 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_743 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_739 fok_BN_742

theorem fxok_BN_743 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_743 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_739 fxok_BN_742

@[expose] def ft_BN_744 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 3200000⟩ .leafEmpty .leafOk))

theorem fok_BN_744 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_744 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_744 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_744 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_745 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3379431, 32000000⟩ .leafEmpty .leafOk) .leafOk)))) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk)))

theorem fok_BN_745 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_745 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_745 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_745 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_746 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_744 ft_BN_745

theorem fok_BN_746 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_746 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_744 fok_BN_745

theorem fxok_BN_746 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_746 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_744 fxok_BN_745

@[expose] def ft_BN_747 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_743 ft_BN_746

theorem fok_BN_747 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_747 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_743 fok_BN_746

theorem fxok_BN_747 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_747 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_743 fxok_BN_746

@[expose] def ft_BN_748 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_748 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_748 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_748 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_748 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_749 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_749 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_749 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_749 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_749 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_750 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk (.split 2 ⟨false, 621, 2560⟩ .leafEmpty .leafOk)) .leafOk))

theorem fok_BN_750 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_750 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_750 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_750 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_751 : FiniteInitTree4 := .split 2 ⟨false, 299, 1280⟩ ft_BN_749 ft_BN_750

theorem fok_BN_751 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_751 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_749 fok_BN_750

theorem fxok_BN_751 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_751 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 299, 1280⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 299, 1280⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_749 fxok_BN_750

@[expose] def ft_BN_752 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_752 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_752 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_752 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_752 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_753 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_751 ft_BN_752

theorem fok_BN_753 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_753 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_751 fok_BN_752

theorem fxok_BN_753 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_753 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_751 fxok_BN_752

@[expose] def ft_BN_754 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ .leafOk (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 299, 1280⟩ .leafEmpty .leafOk))

theorem fok_BN_754 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_754 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_754 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_754 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_755 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_753 ft_BN_754

theorem fok_BN_755 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_755 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_753 fok_BN_754

theorem fxok_BN_755 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_755 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_753 fxok_BN_754

@[expose] def ft_BN_756 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_748 ft_BN_755

theorem fok_BN_756 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_756 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_748 fok_BN_755

theorem fxok_BN_756 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_756 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_748 fxok_BN_755

@[expose] def ft_BN_757 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_757 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_757 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_757 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_757 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_758 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 256⟩ .leafEmpty (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty))))

theorem fok_BN_758 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_758 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_758 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_758 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_759 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_757 ft_BN_758

theorem fok_BN_759 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_759 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_757 fok_BN_758

theorem fxok_BN_759 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_759 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_757 fxok_BN_758

@[expose] def ft_BN_760 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk) (.split 2 ⟨false, 69, 256⟩ .leafOk (.split 0 ⟨false, 181, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) .leafOk))))

theorem fok_BN_760 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_760 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_760 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_760 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_761 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_759 ft_BN_760

theorem fok_BN_761 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_761 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_759 fok_BN_760

theorem fxok_BN_761 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_761 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_759 fxok_BN_760

@[expose] def ft_BN_762 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk (.split 2 ⟨false, 667, 2560⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_762 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_762 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_762 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_762 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_763 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk)) .leafOk) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk (.split 2 ⟨false, 713, 2560⟩ .leafOk (.split 0 ⟨false, 367, 320⟩ .leafOk .leafOk))) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk)))

theorem fok_BN_763 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_763 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_763 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_763 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_764 : FiniteInitTree4 := .split 2 ⟨false, 69, 256⟩ ft_BN_762 ft_BN_763

theorem fok_BN_764 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_764 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_762 fok_BN_763

theorem fxok_BN_764 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_764 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_762 fxok_BN_763

@[expose] def ft_BN_765 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7249993, 16000000⟩ .leafEmpty (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 667, 2560⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_765 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_765 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_765 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_765 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_766 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 7249993, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 921663, 6400000⟩ (.split 2 ⟨false, 713, 2560⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_766 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_766 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_766 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_766 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_767 : FiniteInitTree4 := .split 2 ⟨false, 69, 256⟩ ft_BN_765 ft_BN_766

theorem fok_BN_767 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_767 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_765 fok_BN_766

theorem fxok_BN_767 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_767 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_765 fxok_BN_766

@[expose] def ft_BN_768 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_764 ft_BN_767

theorem fok_BN_768 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_768 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_764 fok_BN_767

theorem fxok_BN_768 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ } ft_BN_768 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_764 fxok_BN_767

@[expose] def ft_BN_769 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ .leafOk (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3993873, 32000000⟩ .leafOk .leafOk))))

theorem fok_BN_769 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_769 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_769 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_769 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_770 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_770 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_770 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_770 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_770 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_771 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 7315211, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk (.split 2 ⟨false, 713, 2560⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)))

theorem fok_BN_771 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_771 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_771 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_771 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_772 : FiniteInitTree4 := .split 2 ⟨false, 69, 256⟩ ft_BN_770 ft_BN_771

theorem fok_BN_772 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_772 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_770 fok_BN_771

theorem fxok_BN_772 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_772 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 69, 256⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 256⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_770 fxok_BN_771

@[expose] def ft_BN_773 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_769 ft_BN_772

theorem fok_BN_773 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_773 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_769 fok_BN_772

theorem fxok_BN_773 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_773 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_769 fxok_BN_772

@[expose] def ft_BN_774 : FiniteInitTree4 := .split 3 ⟨false, 3641301, 8000000⟩ ft_BN_768 ft_BN_773

theorem fok_BN_774 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_774 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_768 fok_BN_773

theorem fxok_BN_774 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_774 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨3641301, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3641301, 8000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_768 fxok_BN_773

@[expose] def ft_BN_775 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_761 ft_BN_774

theorem fok_BN_775 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_775 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_761 fok_BN_774

theorem fxok_BN_775 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_775 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_761 fxok_BN_774

@[expose] def ft_BN_776 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_756 ft_BN_775

theorem fok_BN_776 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_776 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_756 fok_BN_775

theorem fxok_BN_776 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_776 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_756 fxok_BN_775

@[expose] def ft_BN_777 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_747 ft_BN_776

theorem fok_BN_777 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_777 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_747 fok_BN_776

theorem fxok_BN_777 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ } ft_BN_777 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_747 fxok_BN_776

@[expose] def ft_BN_778 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) .leafOk)) .leafOk))

theorem fok_BN_778 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_778 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_778 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_778 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_779 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3706519, 8000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_779 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_779 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_779 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_779 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_780 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_778 ft_BN_779

theorem fok_BN_780 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_780 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_778 fok_BN_779

theorem fxok_BN_780 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_780 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_778 fxok_BN_779

@[expose] def ft_BN_781 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk))

theorem fok_BN_781 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_781 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_781 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_781 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_782 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 299, 1280⟩ .leafEmpty (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7380429, 16000000⟩ .leafOk (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_782 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_782 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_782 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_782 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_783 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 299, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk) (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk)) (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk))

theorem fok_BN_783 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_783 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_783 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_783 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_784 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_782 ft_BN_783

theorem fok_BN_784 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_784 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_782 fok_BN_783

theorem fxok_BN_784 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_784 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_782 fxok_BN_783

@[expose] def ft_BN_785 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_781 ft_BN_784

theorem fok_BN_785 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_785 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_781 fok_BN_784

theorem fxok_BN_785 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_785 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_781 fxok_BN_784

@[expose] def ft_BN_786 : FiniteInitTree4 :=
  (.split 3 ⟨false, 3706519, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk))

theorem fok_BN_786 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_786 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_786 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_786 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_787 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk)

theorem fok_BN_787 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_787 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_787 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_787 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_788 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 183, 160⟩ (.split 3 ⟨false, 7380429, 16000000⟩ .leafOk (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7380429, 16000000⟩ (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk) (.split 1 ⟨false, 921663, 6400000⟩ .leafOk .leafOk))))

theorem fok_BN_788 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_788 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_788 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_788 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_789 : FiniteInitTree4 := .split 1 ⟨false, 2150547, 16000000⟩ ft_BN_787 ft_BN_788

theorem fok_BN_789 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_789 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_787 fok_BN_788

theorem fxok_BN_789 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ } ft_BN_789 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 2150547, 16000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 16000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_787 fxok_BN_788

@[expose] def ft_BN_790 : FiniteInitTree4 :=
  (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 7445647, 16000000⟩ .leafOk .leafOk)) .leafOk) (.split 2 ⟨false, 69, 256⟩ .leafOk .leafOk))

theorem fok_BN_790 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_790 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_790 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_790 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_791 : FiniteInitTree4 := .split 3 ⟨false, 3706519, 8000000⟩ ft_BN_789 ft_BN_790

theorem fok_BN_791 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_791 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_789 fok_BN_790

theorem fxok_BN_791 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_791 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨3706519, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_789 fxok_BN_790

@[expose] def ft_BN_792 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_786 ft_BN_791

theorem fok_BN_792 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_792 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_786 fok_BN_791

theorem fxok_BN_792 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_792 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_786 fxok_BN_791

@[expose] def ft_BN_793 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_785 ft_BN_792

theorem fok_BN_793 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_793 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_785 fok_BN_792

theorem fxok_BN_793 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_793 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_785 fxok_BN_792

@[expose] def ft_BN_794 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_780 ft_BN_793

theorem fok_BN_794 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_794 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_780 fok_BN_793

theorem fxok_BN_794 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_794 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_780 fxok_BN_793

@[expose] def ft_BN_795 : FiniteInitTree4 := .split 3 ⟨false, 367391, 800000⟩ ft_BN_777 ft_BN_794

theorem fok_BN_795 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_795 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_777 fok_BN_794

theorem fxok_BN_795 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_795 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨367391, 800000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨367391, 800000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_777 fxok_BN_794

@[expose] def ft_BN_796 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_738 ft_BN_795

theorem fok_BN_796 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_796 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_738 fok_BN_795

theorem fxok_BN_796 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_796 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_738 fxok_BN_795

end BerryEsseen.Data.Finite12To14.Floor12

end
