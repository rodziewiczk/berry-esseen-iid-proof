module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 6652. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_6572 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1502173, 3200000⟩ (.split 1 ⟨false, 8909409, 32000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 8909409, 32000000⟩ .leafEmpty (.split 2 ⟨false, 1541, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 15054339, 32000000⟩ .leafEmpty (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafEmpty))))))

theorem fok_BN_6572 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6572 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6572 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6572 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6573 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6573 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6573 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6573 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6573 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6574 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 29945633, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_6574 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6574 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6574 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6574 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6575 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk)))) .leafEmpty))

theorem fok_BN_6575 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6575 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6575 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6575 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6576 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_6574 ft_BN_6575

theorem fok_BN_6576 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6576 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6574 fok_BN_6575

theorem fxok_BN_6576 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6576 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6574 fxok_BN_6575

@[expose] def ft_BN_6577 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6573 ft_BN_6576

theorem fok_BN_6577 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6577 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6573 fok_BN_6576

theorem fxok_BN_6577 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6577 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6573 fxok_BN_6576

@[expose] def ft_BN_6578 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6578 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6578 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6578 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6578 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6579 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_6577 ft_BN_6578

theorem fok_BN_6579 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6579 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6577 fok_BN_6578

theorem fxok_BN_6579 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6579 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6577 fxok_BN_6578

@[expose] def ft_BN_6580 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6580 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6580 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6580 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6580 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6581 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6581 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6581 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6581 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ } ft_BN_6581 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6582 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30010851, 64000000⟩ .leafEmpty (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ (.split 0 ⟨false, 1469, 1280⟩ .leafEmpty (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 1469, 1280⟩ .leafEmpty (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty))

theorem fok_BN_6582 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6582 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6582 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6582 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6583 : FiniteInitTree4 :=
  (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 59989093, 128000000⟩ .leafEmpty (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 59989093, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_6583 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1219, 2048⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6583 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6583 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1219, 2048⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6583 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6584 : FiniteInitTree4 :=
  (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 59989093, 128000000⟩ .leafEmpty (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 59989093, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafOk)))

theorem fok_BN_6584 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 1219, 2048⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6584 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6584 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 1219, 2048⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6584 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6585 : FiniteInitTree4 := .split 2 ⟨false, 1219, 2048⟩ ft_BN_6583 ft_BN_6584

theorem fok_BN_6585 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6585 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1219, 2048⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 1219, 2048⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6583 fok_BN_6584

theorem fxok_BN_6585 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6585 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1219, 2048⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 1219, 2048⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6583 fxok_BN_6584

@[expose] def ft_BN_6586 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6586 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6586 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6586 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6586 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6587 : FiniteInitTree4 := .split 1 ⟨false, 35944857, 128000000⟩ ft_BN_6585 ft_BN_6586

theorem fok_BN_6587 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6587 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6585 fok_BN_6586

theorem fxok_BN_6587 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6587 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6585 fxok_BN_6586

@[expose] def ft_BN_6588 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1219, 2048⟩ (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_6588 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6588 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6588 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6588 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6589 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_6589 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6589 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6589 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6589 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6590 : FiniteInitTree4 := .split 1 ⟨false, 35944857, 128000000⟩ ft_BN_6588 ft_BN_6589

theorem fok_BN_6590 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6590 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6588 fok_BN_6589

theorem fxok_BN_6590 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6590 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 35944857, 128000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 35944857, 128000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6588 fxok_BN_6589

@[expose] def ft_BN_6591 : FiniteInitTree4 := .split 3 ⟨false, 30010851, 64000000⟩ ft_BN_6587 ft_BN_6590

theorem fok_BN_6591 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6591 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6587 fok_BN_6590

theorem fxok_BN_6591 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6591 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6587 fxok_BN_6590

@[expose] def ft_BN_6592 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6582 ft_BN_6591

theorem fok_BN_6592 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6592 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6582 fok_BN_6591

theorem fxok_BN_6592 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6592 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6582 fxok_BN_6591

@[expose] def ft_BN_6593 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30010851, 64000000⟩ .leafEmpty (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty))

theorem fok_BN_6593 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6593 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6593 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6593 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6594 : FiniteInitTree4 :=
  (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 59989093, 128000000⟩ .leafEmpty (.split 1 ⟨false, 71582493, 256000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 59989093, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 71582493, 256000000⟩ .leafEmpty .leafOk))) .leafEmpty) .leafEmpty)

theorem fok_BN_6594 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6594 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6594 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ } ft_BN_6594 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6595 : FiniteInitTree4 :=
  (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 60054311, 128000000⟩ (.split 1 ⟨false, 71582493, 256000000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty) .leafOk)

theorem fok_BN_6595 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6595 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6595 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6595 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6596 : FiniteInitTree4 := .split 3 ⟨false, 30010851, 64000000⟩ ft_BN_6594 ft_BN_6595

theorem fok_BN_6596 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6596 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6594 fok_BN_6595

theorem fxok_BN_6596 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6596 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨30010851, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨30010851, 64000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6594 fxok_BN_6595

@[expose] def ft_BN_6597 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6593 ft_BN_6596

theorem fok_BN_6597 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6597 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6593 fok_BN_6596

theorem fxok_BN_6597 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6597 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6593 fxok_BN_6596

@[expose] def ft_BN_6598 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_6592 ft_BN_6597

theorem fok_BN_6598 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6598 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6592 fok_BN_6597

theorem fxok_BN_6598 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6598 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6592 fxok_BN_6597

@[expose] def ft_BN_6599 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6599 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6599 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6599 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6599 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6600 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_6598 ft_BN_6599

theorem fok_BN_6600 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6600 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6598 fok_BN_6599

theorem fxok_BN_6600 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6600 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6598 fxok_BN_6599

@[expose] def ft_BN_6601 : FiniteInitTree4 := .split 3 ⟨false, 14989121, 32000000⟩ ft_BN_6581 ft_BN_6600

theorem fok_BN_6601 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6601 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6581 fok_BN_6600

theorem fxok_BN_6601 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6601 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨14989121, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨14989121, 32000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6581 fxok_BN_6600

@[expose] def ft_BN_6602 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6580 ft_BN_6601

theorem fok_BN_6602 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6602 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6580 fok_BN_6601

theorem fxok_BN_6602 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6602 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6580 fxok_BN_6601

@[expose] def ft_BN_6603 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14989121, 32000000⟩ .leafEmpty (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30010851, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafOk))) .leafEmpty) .leafEmpty)))

theorem fok_BN_6603 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6603 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6603 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6603 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6604 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_6602 ft_BN_6603

theorem fok_BN_6604 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6604 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6602 fok_BN_6603

theorem fxok_BN_6604 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6604 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6602 fxok_BN_6603

@[expose] def ft_BN_6605 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_6579 ft_BN_6604

theorem fok_BN_6605 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6605 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6579 fok_BN_6604

theorem fxok_BN_6605 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ } ft_BN_6605 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6579 fxok_BN_6604

@[expose] def ft_BN_6606 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_6606 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6606 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6606 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6606 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6607 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_6607 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6607 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6607 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6607 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6608 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30141287, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk)))))

theorem fok_BN_6608 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6608 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6608 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6608 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6609 : FiniteInitTree4 := .split 3 ⟨false, 15054339, 32000000⟩ ft_BN_6607 ft_BN_6608

theorem fok_BN_6609 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6609 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6607 fok_BN_6608

theorem fxok_BN_6609 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6609 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6607 fxok_BN_6608

@[expose] def ft_BN_6610 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6606 ft_BN_6609

theorem fok_BN_6610 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6610 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6606 fok_BN_6609

theorem fxok_BN_6610 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6610 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6606 fxok_BN_6609

@[expose] def ft_BN_6611 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6611 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6611 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6611 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6611 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6612 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_6610 ft_BN_6611

theorem fok_BN_6612 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6612 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6610 fok_BN_6611

theorem fxok_BN_6612 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6612 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6610 fxok_BN_6611

@[expose] def ft_BN_6613 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15054339, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 3059, 5120⟩ .leafEmpty (.split 0 ⟨false, 733, 640⟩ .leafEmpty (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty))))))

theorem fok_BN_6613 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6613 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6613 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6613 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6614 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 3059, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30076069, 64000000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 30076069, 64000000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))))

theorem fok_BN_6614 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6614 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6614 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6614 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6615 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk))

theorem fok_BN_6615 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6615 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6615 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6615 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6616 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafEmpty .leafOk)

theorem fok_BN_6616 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6616 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6616 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6616 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6617 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_6617 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6617 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6617 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6617 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6618 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_6618 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6618 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6618 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6618 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6619 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6617 ft_BN_6618

theorem fok_BN_6619 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6619 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6617 fok_BN_6618

theorem fxok_BN_6619 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6619 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6617 fxok_BN_6618

@[expose] def ft_BN_6620 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_6616 ft_BN_6619

theorem fok_BN_6620 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6620 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6616 fok_BN_6619

theorem fxok_BN_6620 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6620 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6616 fxok_BN_6619

@[expose] def ft_BN_6621 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_6615 ft_BN_6620

theorem fok_BN_6621 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6621 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6615 fok_BN_6620

theorem fxok_BN_6621 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6621 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6615 fxok_BN_6620

@[expose] def ft_BN_6622 : FiniteInitTree4 := .split 3 ⟨false, 15054339, 32000000⟩ ft_BN_6614 ft_BN_6621

theorem fok_BN_6622 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6622 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6614 fok_BN_6621

theorem fxok_BN_6622 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6622 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6614 fxok_BN_6621

@[expose] def ft_BN_6623 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6613 ft_BN_6622

theorem fok_BN_6623 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6623 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6613 fok_BN_6622

theorem fxok_BN_6623 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6623 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6613 fxok_BN_6622

@[expose] def ft_BN_6624 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_6624 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6624 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6624 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6624 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6625 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 733, 640⟩ .leafEmpty (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 733, 640⟩ .leafEmpty (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty)))))

theorem fok_BN_6625 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6625 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6625 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6625 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6626 : FiniteInitTree4 := .split 3 ⟨false, 15054339, 32000000⟩ ft_BN_6624 ft_BN_6625

theorem fok_BN_6626 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6626 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6624 fok_BN_6625

theorem fxok_BN_6626 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6626 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6624 fxok_BN_6625

@[expose] def ft_BN_6627 : FiniteInitTree4 :=
  (.split 2 ⟨false, 621, 1024⟩ .leafOk .leafEmpty)

theorem fok_BN_6627 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6627 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6627 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6627 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6628 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30076069, 64000000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_6628 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6628 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6628 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6628 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6629 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30076069, 64000000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_6629 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6629 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6629 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6629 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6630 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30076069, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6233, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty (.split 3 ⟨false, 60184747, 128000000⟩ .leafEmpty (.split 1 ⟨false, 73425819, 256000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty (.split 3 ⟨false, 60184747, 128000000⟩ .leafEmpty (.split 1 ⟨false, 73425819, 256000000⟩ .leafOk .leafEmpty))))))

theorem fok_BN_6630 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6630 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6630 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6630 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6631 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6629 ft_BN_6630

theorem fok_BN_6631 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6631 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6629 fok_BN_6630

theorem fxok_BN_6631 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6631 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6629 fxok_BN_6630

@[expose] def ft_BN_6632 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_6628 ft_BN_6631

theorem fok_BN_6632 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6632 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6628 fok_BN_6631

theorem fxok_BN_6632 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6632 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6628 fxok_BN_6631

@[expose] def ft_BN_6633 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_6627 ft_BN_6632

theorem fok_BN_6633 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6633 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6627 fok_BN_6632

theorem fxok_BN_6633 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ } ft_BN_6633 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6627 fxok_BN_6632

@[expose] def ft_BN_6634 : FiniteInitTree4 :=
  (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30141287, 64000000⟩ .leafOk (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_6634 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6634 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6634 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6634 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6635 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk))

theorem fok_BN_6635 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6635 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6635 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6635 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6636 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk) (.split 2 ⟨false, 6187, 10240⟩ .leafEmpty (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 12049993, 25600000⟩ (.split 1 ⟨false, 73425819, 256000000⟩ .leafOk .leafEmpty) .leafOk)))) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_6636 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6636 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6636 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6636 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6637 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6635 ft_BN_6636

theorem fok_BN_6637 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6637 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6635 fok_BN_6636

theorem fxok_BN_6637 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6637 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6635 fxok_BN_6636

@[expose] def ft_BN_6638 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30141287, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk))

theorem fok_BN_6638 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6638 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6638 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6638 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6639 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_6639 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 36559299, 128000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ } ft_BN_6639 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6639 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 36559299, 128000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ } ft_BN_6639 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6640 : FiniteInitTree4 :=
  (.split 2 ⟨false, 6233, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 12049993, 25600000⟩ (.split 1 ⟨false, 73425819, 256000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 12049993, 25600000⟩ (.split 1 ⟨false, 73425819, 256000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 12049993, 25600000⟩ (.split 1 ⟨false, 73425819, 256000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 12049993, 25600000⟩ (.split 1 ⟨false, 73425819, 256000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_6640 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 36559299, 128000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ } ft_BN_6640 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6640 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 36559299, 128000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ } ft_BN_6640 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6641 : FiniteInitTree4 := .split 1 ⟨false, 36559299, 128000000⟩ ft_BN_6639 ft_BN_6640

theorem fok_BN_6641 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ } ft_BN_6641 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 36559299, 128000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 36559299, 128000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6639 fok_BN_6640

theorem fxok_BN_6641 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ } ft_BN_6641 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 36559299, 128000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 36559299, 128000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6639 fxok_BN_6640

@[expose] def ft_BN_6642 : FiniteInitTree4 :=
  (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk)

theorem fok_BN_6642 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨30141287, 64000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6642 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6642 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨30141287, 64000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6642 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6643 : FiniteInitTree4 := .split 3 ⟨false, 30141287, 64000000⟩ ft_BN_6641 ft_BN_6642

theorem fok_BN_6643 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6643 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨30141287, 64000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6641 fok_BN_6642

theorem fxok_BN_6643 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6643 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨30141287, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨30141287, 64000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6641 fxok_BN_6642

@[expose] def ft_BN_6644 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_6638 ft_BN_6643

theorem fok_BN_6644 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6644 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6638 fok_BN_6643

theorem fxok_BN_6644 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6644 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6638 fxok_BN_6643

@[expose] def ft_BN_6645 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_6637 ft_BN_6644

theorem fok_BN_6645 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6645 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6637 fok_BN_6644

theorem fxok_BN_6645 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6645 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6637 fxok_BN_6644

@[expose] def ft_BN_6646 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_6634 ft_BN_6645

theorem fok_BN_6646 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6646 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6634 fok_BN_6645

theorem fxok_BN_6646 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6646 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6634 fxok_BN_6645

@[expose] def ft_BN_6647 : FiniteInitTree4 := .split 3 ⟨false, 15054339, 32000000⟩ ft_BN_6633 ft_BN_6646

theorem fok_BN_6647 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6647 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6633 fok_BN_6646

theorem fxok_BN_6647 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6647 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨15054339, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15054339, 32000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6633 fxok_BN_6646

@[expose] def ft_BN_6648 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_6626 ft_BN_6647

theorem fok_BN_6648 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6648 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6626 fok_BN_6647

theorem fxok_BN_6648 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6648 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6626 fxok_BN_6647

@[expose] def ft_BN_6649 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_6623 ft_BN_6648

theorem fok_BN_6649 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6649 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6623 fok_BN_6648

theorem fxok_BN_6649 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6649 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6623 fxok_BN_6648

@[expose] def ft_BN_6650 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_6612 ft_BN_6649

theorem fok_BN_6650 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6650 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6612 fok_BN_6649

theorem fxok_BN_6650 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6650 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6612 fxok_BN_6649

@[expose] def ft_BN_6651 : FiniteInitTree4 := .split 3 ⟨false, 1502173, 3200000⟩ ft_BN_6605 ft_BN_6650

theorem fok_BN_6651 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6651 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6605 fok_BN_6650

theorem fxok_BN_6651 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6651 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1502173, 3200000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1502173, 3200000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6605 fxok_BN_6650

@[expose] def ft_BN_6652 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_6572 ft_BN_6651

theorem fok_BN_6652 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6652 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6572 fok_BN_6651

theorem fxok_BN_6652 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ } ft_BN_6652 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨3771737, 8000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6572 fxok_BN_6651

end BerryEsseen.Data.Finite12To14.Floor12

end
