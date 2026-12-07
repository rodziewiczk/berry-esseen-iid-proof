module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4838. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_4732 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14989121, 32000000⟩ .leafOk (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4732 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4732 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4732 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4732 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4733 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_4733 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4733 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4733 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4733 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4734 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4732 ft_BN_4733

theorem fok_BN_4734 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4734 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4732 fok_BN_4733

theorem fxok_BN_4734 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4734 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4732 fxok_BN_4733

@[expose] def ft_BN_4735 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4735 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4735 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4735 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4735 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4736 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4736 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4736 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4736 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4736 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4737 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4735 ft_BN_4736

theorem fok_BN_4737 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4737 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4735 fok_BN_4736

theorem fxok_BN_4737 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4737 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4735 fxok_BN_4736

@[expose] def ft_BN_4738 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4734 ft_BN_4737

theorem fok_BN_4738 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4738 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4734 fok_BN_4737

theorem fxok_BN_4738 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4738 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4734 fxok_BN_4737

@[expose] def ft_BN_4739 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1403, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ .leafOk (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_4739 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4739 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4739 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4739 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4740 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4740 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4740 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4740 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4740 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4741 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4741 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4741 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4741 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4741 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4742 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4740 ft_BN_4741

theorem fok_BN_4742 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4742 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4740 fok_BN_4741

theorem fxok_BN_4742 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4742 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4740 fxok_BN_4741

@[expose] def ft_BN_4743 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4739 ft_BN_4742

theorem fok_BN_4743 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4743 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4739 fok_BN_4742

theorem fxok_BN_4743 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4743 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4739 fxok_BN_4742

@[expose] def ft_BN_4744 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4738 ft_BN_4743

theorem fok_BN_4744 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4744 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4738 fok_BN_4743

theorem fxok_BN_4744 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4744 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4738 fxok_BN_4743

@[expose] def ft_BN_4745 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_4745 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4745 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4745 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4745 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4746 : FiniteInitTree4 :=
  (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 6451641, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 6451641, 25600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 6451641, 25600000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk))

theorem fok_BN_4746 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4746 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4746 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4746 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4747 : FiniteInitTree4 :=
  (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2783, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk)))))

theorem fok_BN_4747 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4747 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4747 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4747 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4748 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_4746 ft_BN_4747

theorem fok_BN_4748 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4748 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4746 fok_BN_4747

theorem fxok_BN_4748 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4748 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4746 fxok_BN_4747

@[expose] def ft_BN_4749 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4745 ft_BN_4748

theorem fok_BN_4749 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4749 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4745 fok_BN_4748

theorem fxok_BN_4749 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4749 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4745 fxok_BN_4748

@[expose] def ft_BN_4750 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_4750 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4750 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4750 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4750 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4751 : FiniteInitTree4 :=
  (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 29945633, 64000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 6451641, 25600000⟩ .leafOk .leafOk) .leafOk)) .leafOk) (.split 2 ⟨false, 2829, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29945633, 64000000⟩ .leafOk (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk)))))

theorem fok_BN_4751 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4751 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4751 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4751 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4752 : FiniteInitTree4 :=
  (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_4752 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4752 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4752 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4752 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4753 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_4751 ft_BN_4752

theorem fok_BN_4753 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4753 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4751 fok_BN_4752

theorem fxok_BN_4753 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4753 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4751 fxok_BN_4752

@[expose] def ft_BN_4754 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4750 ft_BN_4753

theorem fok_BN_4754 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4754 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4750 fok_BN_4753

theorem fxok_BN_4754 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4754 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4750 fxok_BN_4753

@[expose] def ft_BN_4755 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4749 ft_BN_4754

theorem fok_BN_4755 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4755 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4749 fok_BN_4754

theorem fxok_BN_4755 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4755 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4749 fxok_BN_4754

@[expose] def ft_BN_4756 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_4756 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4756 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4756 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4756 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4757 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk))

theorem fok_BN_4757 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4757 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4757 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4757 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4758 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2829, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 29945633, 64000000⟩ .leafEmpty (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty))))) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4758 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4758 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4758 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4758 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4759 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4757 ft_BN_4758

theorem fok_BN_4759 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4759 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4757 fok_BN_4758

theorem fxok_BN_4759 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4759 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4757 fxok_BN_4758

@[expose] def ft_BN_4760 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4756 ft_BN_4759

theorem fok_BN_4760 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4760 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4756 fok_BN_4759

theorem fxok_BN_4760 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4760 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4756 fxok_BN_4759

@[expose] def ft_BN_4761 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4755 ft_BN_4760

theorem fok_BN_4761 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4761 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4755 fok_BN_4760

theorem fxok_BN_4761 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4761 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4755 fxok_BN_4760

@[expose] def ft_BN_4762 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4762 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4762 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4762 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4762 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4763 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4763 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4763 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4763 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4763 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4764 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4762 ft_BN_4763

theorem fok_BN_4764 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4764 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4762 fok_BN_4763

theorem fxok_BN_4764 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4764 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4762 fxok_BN_4763

@[expose] def ft_BN_4765 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty .leafOk))))

theorem fok_BN_4765 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4765 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4765 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4765 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4766 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk))

theorem fok_BN_4766 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4766 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4766 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4766 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4767 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30076069, 64000000⟩ .leafOk (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk))

theorem fok_BN_4767 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4767 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4767 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4767 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4768 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2829, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2829, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30141287, 64000000⟩ .leafOk (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk)))))

theorem fok_BN_4768 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4768 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4768 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4768 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4769 : FiniteInitTree4 := .split 3 ⟨false, 15054339, 32000000⟩ ft_BN_4767 ft_BN_4768

theorem fok_BN_4769 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4769 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4767 fok_BN_4768

theorem fxok_BN_4769 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4769 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4767 fxok_BN_4768

@[expose] def ft_BN_4770 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4766 ft_BN_4769

theorem fok_BN_4770 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4770 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4766 fok_BN_4769

theorem fxok_BN_4770 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4770 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4766 fxok_BN_4769

@[expose] def ft_BN_4771 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_4765 ft_BN_4770

theorem fok_BN_4771 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4771 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4765 fok_BN_4770

theorem fxok_BN_4771 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4771 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4765 fxok_BN_4770

@[expose] def ft_BN_4772 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4764 ft_BN_4771

theorem fok_BN_4772 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4772 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4764 fok_BN_4771

theorem fxok_BN_4772 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4772 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4764 fxok_BN_4771

@[expose] def ft_BN_4773 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4761 ft_BN_4772

theorem fok_BN_4773 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4773 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4761 fok_BN_4772

theorem fxok_BN_4773 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4773 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4761 fxok_BN_4772

@[expose] def ft_BN_4774 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4744 ft_BN_4773

theorem fok_BN_4774 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4774 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4744 fok_BN_4773

theorem fxok_BN_4774 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4774 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4744 fxok_BN_4773

@[expose] def ft_BN_4775 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_4775 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4775 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4775 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4775 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4776 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk) (.split 2 ⟨false, 575, 1024⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk))))

theorem fok_BN_4776 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4776 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4776 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4776 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4777 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty (.split 2 ⟨false, 2921, 5120⟩ .leafOk (.split 0 ⟨false, 729, 640⟩ .leafEmpty .leafOk)))) (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4777 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4777 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4777 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4777 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4778 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4776 ft_BN_4777

theorem fok_BN_4778 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4778 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4776 fok_BN_4777

theorem fxok_BN_4778 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4778 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4776 fxok_BN_4777

@[expose] def ft_BN_4779 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4775 ft_BN_4778

theorem fok_BN_4779 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4779 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4775 fok_BN_4778

theorem fxok_BN_4779 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4779 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4775 fxok_BN_4778

@[expose] def ft_BN_4780 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1449, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_4780 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4780 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4780 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4780 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4781 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4781 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4781 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4781 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4781 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4782 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4782 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4782 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4782 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4782 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4783 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4781 ft_BN_4782

theorem fok_BN_4783 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4783 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4781 fok_BN_4782

theorem fxok_BN_4783 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4783 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4781 fxok_BN_4782

@[expose] def ft_BN_4784 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4780 ft_BN_4783

theorem fok_BN_4784 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4784 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4780 fok_BN_4783

theorem fxok_BN_4784 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4784 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4780 fxok_BN_4783

@[expose] def ft_BN_4785 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4779 ft_BN_4784

theorem fok_BN_4785 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4785 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4779 fok_BN_4784

theorem fxok_BN_4785 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4785 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4779 fxok_BN_4784

@[expose] def ft_BN_4786 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)))

theorem fok_BN_4786 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4786 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4786 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4786 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4787 : FiniteInitTree4 :=
  (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 32872647, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 32872647, 128000000⟩ .leafEmpty .leafOk)))))

theorem fok_BN_4787 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4787 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4787 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4787 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4788 : FiniteInitTree4 :=
  (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 32872647, 128000000⟩ .leafOk .leafOk) .leafOk)) .leafOk))

theorem fok_BN_4788 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4788 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4788 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4788 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4789 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_4787 ft_BN_4788

theorem fok_BN_4789 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4789 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4787 fok_BN_4788

theorem fxok_BN_4789 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4789 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4787 fxok_BN_4788

@[expose] def ft_BN_4790 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4786 ft_BN_4789

theorem fok_BN_4790 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4790 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4786 fok_BN_4789

theorem fxok_BN_4790 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4790 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4786 fxok_BN_4789

@[expose] def ft_BN_4791 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4791 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4791 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4791 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4791 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4792 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4790 ft_BN_4791

theorem fok_BN_4792 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4792 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4790 fok_BN_4791

theorem fxok_BN_4792 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4792 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4790 fxok_BN_4791

@[expose] def ft_BN_4793 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4793 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4793 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4793 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4793 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4794 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk) (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk)))

theorem fok_BN_4794 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4794 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4794 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4794 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4795 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_4793 ft_BN_4794

theorem fok_BN_4795 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4795 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4793 fok_BN_4794

theorem fxok_BN_4795 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4795 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4793 fxok_BN_4794

@[expose] def ft_BN_4796 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))

theorem fok_BN_4796 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4796 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4796 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4796 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4797 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4797 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4797 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4797 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4797 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4798 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_4798 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4798 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4798 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4798 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4799 : FiniteInitTree4 := .split 2 ⟨false, 575, 1024⟩ ft_BN_4797 ft_BN_4798

theorem fok_BN_4799 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4799 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4797 fok_BN_4798

theorem fxok_BN_4799 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4799 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 575, 1024⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 575, 1024⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4797 fxok_BN_4798

@[expose] def ft_BN_4800 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_4796 ft_BN_4799

theorem fok_BN_4800 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4800 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4796 fok_BN_4799

theorem fxok_BN_4800 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4800 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4796 fxok_BN_4799

@[expose] def ft_BN_4801 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk))))

theorem fok_BN_4801 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4801 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4801 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4801 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4802 : FiniteInitTree4 :=
  (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk))))

theorem fok_BN_4802 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4802 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4802 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4802 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4803 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_4801 ft_BN_4802

theorem fok_BN_4803 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4803 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4801 fok_BN_4802

theorem fxok_BN_4803 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4803 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4801 fxok_BN_4802

@[expose] def ft_BN_4804 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_4800 ft_BN_4803

theorem fok_BN_4804 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4804 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4800 fok_BN_4803

theorem fxok_BN_4804 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4804 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4800 fxok_BN_4803

@[expose] def ft_BN_4805 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4795 ft_BN_4804

theorem fok_BN_4805 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4805 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4795 fok_BN_4804

theorem fxok_BN_4805 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4805 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4795 fxok_BN_4804

@[expose] def ft_BN_4806 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14989121, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_4806 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4806 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4806 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4806 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4807 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 33487089, 128000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_4807 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4807 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4807 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_4807 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4808 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk (.split 1 ⟨false, 33487089, 128000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 33487089, 128000000⟩ .leafEmpty .leafOk))))

theorem fok_BN_4808 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4808 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4808 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4808 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4809 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))

theorem fok_BN_4809 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4809 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4809 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4809 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4810 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_4808 ft_BN_4809

theorem fok_BN_4810 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4810 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4808 fok_BN_4809

theorem fxok_BN_4810 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4810 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4808 fxok_BN_4809

@[expose] def ft_BN_4811 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_4807 ft_BN_4810

theorem fok_BN_4811 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4811 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4807 fok_BN_4810

theorem fxok_BN_4811 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4811 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4807 fxok_BN_4810

@[expose] def ft_BN_4812 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4806 ft_BN_4811

theorem fok_BN_4812 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4812 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4806 fok_BN_4811

theorem fxok_BN_4812 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4812 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4806 fxok_BN_4811

@[expose] def ft_BN_4813 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4805 ft_BN_4812

theorem fok_BN_4813 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4813 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4805 fok_BN_4812

theorem fxok_BN_4813 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4813 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4805 fxok_BN_4812

@[expose] def ft_BN_4814 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4792 ft_BN_4813

theorem fok_BN_4814 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4814 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4792 fok_BN_4813

theorem fxok_BN_4814 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_4814 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4792 fxok_BN_4813

@[expose] def ft_BN_4815 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_4815 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4815 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4815 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4815 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4816 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30141287, 64000000⟩ .leafOk (.split 1 ⟨false, 6451641, 25600000⟩ .leafEmpty .leafOk))) .leafEmpty) (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)))

theorem fok_BN_4816 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4816 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4816 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4816 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4817 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4815 ft_BN_4816

theorem fok_BN_4817 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4817 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4815 fok_BN_4816

theorem fxok_BN_4817 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4817 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4815 fxok_BN_4816

@[expose] def ft_BN_4818 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafEmpty))))

theorem fok_BN_4818 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4818 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4818 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4818 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4819 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4817 ft_BN_4818

theorem fok_BN_4819 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4819 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4817 fok_BN_4818

theorem fxok_BN_4819 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4819 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4817 fxok_BN_4818

@[expose] def ft_BN_4820 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk) (.split 2 ⟨false, 575, 1024⟩ .leafOk (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk))) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk)))

theorem fok_BN_4820 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4820 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4820 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4820 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4821 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30076069, 64000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 575, 1024⟩ .leafOk .leafOk))

theorem fok_BN_4821 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4821 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4821 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4821 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4822 : FiniteInitTree4 :=
  (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 575, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk)))))

theorem fok_BN_4822 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4822 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4822 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4822 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4823 : FiniteInitTree4 := .split 3 ⟨false, 15054339, 32000000⟩ ft_BN_4821 ft_BN_4822

theorem fok_BN_4823 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4823 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4821 fok_BN_4822

theorem fxok_BN_4823 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4823 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4821 fxok_BN_4822

@[expose] def ft_BN_4824 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4820 ft_BN_4823

theorem fok_BN_4824 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4824 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4820 fok_BN_4823

theorem fxok_BN_4824 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4824 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4820 fxok_BN_4823

@[expose] def ft_BN_4825 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_4825 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4825 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4825 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4825 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4826 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 33487089, 128000000⟩ .leafOk .leafOk) .leafOk) .leafOk) .leafOk)

theorem fok_BN_4826 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4826 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4826 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4826 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4827 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk))))

theorem fok_BN_4827 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4827 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4827 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4827 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4828 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_4826 ft_BN_4827

theorem fok_BN_4828 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4828 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4826 fok_BN_4827

theorem fxok_BN_4828 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_4828 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4826 fxok_BN_4827

@[expose] def ft_BN_4829 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2921, 5120⟩ .leafOk .leafOk)

theorem fok_BN_4829 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4829 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4829 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4829 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4830 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2921, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30141287, 64000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 34101531, 128000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_4830 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4830 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4830 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4830 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4831 : FiniteInitTree4 := .split 1 ⟨false, 3379431, 12800000⟩ ft_BN_4829 ft_BN_4830

theorem fok_BN_4831 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4831 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4829 fok_BN_4830

theorem fxok_BN_4831 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4831 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 3379431, 12800000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3379431, 12800000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4829 fxok_BN_4830

@[expose] def ft_BN_4832 : FiniteInitTree4 := .split 3 ⟨false, 15054339, 32000000⟩ ft_BN_4828 ft_BN_4831

theorem fok_BN_4832 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4832 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4828 fok_BN_4831

theorem fxok_BN_4832 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4832 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4828 fxok_BN_4831

@[expose] def ft_BN_4833 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_4825 ft_BN_4832

theorem fok_BN_4833 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4833 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4825 fok_BN_4832

theorem fxok_BN_4833 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4833 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4825 fxok_BN_4832

@[expose] def ft_BN_4834 : FiniteInitTree4 := .split 2 ⟨false, 1449, 2560⟩ ft_BN_4824 ft_BN_4833

theorem fok_BN_4834 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4834 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4824 fok_BN_4833

theorem fxok_BN_4834 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4834 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 1449, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1449, 2560⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4824 fxok_BN_4833

@[expose] def ft_BN_4835 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4819 ft_BN_4834

theorem fok_BN_4835 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4835 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4819 fok_BN_4834

theorem fxok_BN_4835 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4835 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4819 fxok_BN_4834

@[expose] def ft_BN_4836 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_4814 ft_BN_4835

theorem fok_BN_4836 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4836 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4814 fok_BN_4835

theorem fxok_BN_4836 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4836 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4814 fxok_BN_4835

@[expose] def ft_BN_4837 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_4785 ft_BN_4836

theorem fok_BN_4837 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4837 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4785 fok_BN_4836

theorem fxok_BN_4837 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4837 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4785 fxok_BN_4836

@[expose] def ft_BN_4838 : FiniteInitTree4 := .split 2 ⟨false, 713, 1280⟩ ft_BN_4774 ft_BN_4837

theorem fok_BN_4838 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4838 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4774 fok_BN_4837

theorem fxok_BN_4838 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_4838 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 713, 1280⟩, gu := ⟨false, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4774 fxok_BN_4837

end BerryEsseen.Data.Finite12To14.Floor12

end
