module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 49. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_5 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 161, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_5 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_5 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_5 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_6 : FiniteInitTree4 :=
  (.split 2 ⟨true, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk))

theorem fok_BN_6 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_6 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_6 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_7 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_7 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_8 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 1600000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafOk)))

theorem fok_BN_8 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 161, 320⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_8 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_8 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 161, 320⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_8 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_9 : FiniteInitTree4 := .split 2 ⟨true, 161, 320⟩ ft_BN_7 ft_BN_8

theorem fok_BN_9 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_9 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 161, 320⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7 fok_BN_8

theorem fxok_BN_9 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_9 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 161, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 161, 320⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7 fxok_BN_8

@[expose] def ft_BN_10 : FiniteInitTree4 := .split 1 ⟨true, 921663, 4000000⟩ ft_BN_6 ft_BN_9

theorem fok_BN_10 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_10 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_6 fok_BN_9

theorem fxok_BN_10 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_10 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_6 fxok_BN_9

@[expose] def ft_BN_11 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_5 ft_BN_10

theorem fok_BN_11 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_11 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5 fok_BN_10

theorem fxok_BN_11 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_11 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5 fxok_BN_10

@[expose] def ft_BN_12 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 1600000⟩ .leafOk (.split 2 ⟨true, 253, 640⟩ .leafOk .leafOk)))) (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 1600000⟩ .leafEmpty (.split 2 ⟨true, 207, 640⟩ .leafOk .leafEmpty))))))

theorem fok_BN_12 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_12 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_12 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_12 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_13 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_13 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_13 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_13 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_13 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_14 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 1600000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 1600000⟩ .leafOk .leafOk)))

theorem fok_BN_14 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_14 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_14 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_14 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_15 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 1600000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 1600000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 1600000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 1600000⟩ .leafEmpty .leafOk)))

theorem fok_BN_15 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_15 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_15 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_15 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_16 : FiniteInitTree4 := .split 2 ⟨true, 23, 64⟩ ft_BN_14 ft_BN_15

theorem fok_BN_16 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_16 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_14 fok_BN_15

theorem fxok_BN_16 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_16 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_14 fxok_BN_15

@[expose] def ft_BN_17 : FiniteInitTree4 := .split 1 ⟨true, 921663, 4000000⟩ ft_BN_13 ft_BN_16

theorem fok_BN_17 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_17 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_13 fok_BN_16

theorem fxok_BN_17 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_17 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 921663, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 4000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_13 fxok_BN_16

@[expose] def ft_BN_18 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_12 ft_BN_17

theorem fok_BN_18 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_18 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_12 fok_BN_17

theorem fxok_BN_18 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_18 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_12 fxok_BN_17

@[expose] def ft_BN_19 : FiniteInitTree4 := .split 2 ⟨true, 69, 160⟩ ft_BN_11 ft_BN_18

theorem fok_BN_19 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_19 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_11 fok_BN_18

theorem fxok_BN_19 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_19 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_11 fxok_BN_18

@[expose] def ft_BN_20 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_20 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_20 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_20 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_20 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_21 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 207, 640⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 1771737, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 207, 640⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk)) .leafEmpty) (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 207, 640⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_21 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_21 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_21 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_21 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_22 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_22 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_22 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_22 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_22 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_23 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_21 ft_BN_22

theorem fok_BN_23 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_23 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_21 fok_BN_22

theorem fxok_BN_23 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_23 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_21 fxok_BN_22

@[expose] def ft_BN_24 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_24 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_24 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_24 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_24 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_25 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 207, 640⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 207, 640⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_25 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_25 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_25 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_25 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_26 : FiniteInitTree4 := .split 2 ⟨true, 23, 64⟩ ft_BN_24 ft_BN_25

theorem fok_BN_26 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_26 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_24 fok_BN_25

theorem fxok_BN_26 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_26 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_24 fxok_BN_25

@[expose] def ft_BN_27 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_27 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_27 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_27 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_27 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_28 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_26 ft_BN_27

theorem fok_BN_28 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_28 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_26 fok_BN_27

theorem fxok_BN_28 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_28 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_26 fxok_BN_27

@[expose] def ft_BN_29 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_23 ft_BN_28

theorem fok_BN_29 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_29 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_23 fok_BN_28

theorem fxok_BN_29 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_29 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_23 fxok_BN_28

@[expose] def ft_BN_30 : FiniteInitTree4 := .split 2 ⟨true, 69, 160⟩ ft_BN_20 ft_BN_29

theorem fok_BN_30 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_30 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_20 fok_BN_29

theorem fxok_BN_30 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_30 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_20 fxok_BN_29

@[expose] def ft_BN_31 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_19 ft_BN_30

theorem fok_BN_31 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_31 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_19 fok_BN_30

theorem fxok_BN_31 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_31 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_19 fxok_BN_30

@[expose] def ft_BN_32 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨true, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))

theorem fok_BN_32 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_32 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_32 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_32 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_33 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 161, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨true, 161, 320⟩ .leafOk .leafOk))

theorem fok_BN_33 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_33 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_33 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_33 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_34 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_32 ft_BN_33

theorem fok_BN_34 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_34 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_32 fok_BN_33

theorem fxok_BN_34 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_34 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_32 fxok_BN_33

@[expose] def ft_BN_35 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))

theorem fok_BN_35 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_35 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_35 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_35 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_36 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty) (.split 2 ⟨true, 23, 64⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)))

theorem fok_BN_36 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_36 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_36 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_36 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_37 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_35 ft_BN_36

theorem fok_BN_37 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_37 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_35 fok_BN_36

theorem fxok_BN_37 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_37 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_35 fxok_BN_36

@[expose] def ft_BN_38 : FiniteInitTree4 := .split 2 ⟨true, 69, 160⟩ ft_BN_34 ft_BN_37

theorem fok_BN_38 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_38 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_34 fok_BN_37

theorem fxok_BN_38 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_38 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_34 fxok_BN_37

@[expose] def ft_BN_39 : FiniteInitTree4 :=
  (.split 3 ⟨false, 967391, 2000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 4000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_39 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_39 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_39 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_39 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_40 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_40 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_40 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_40 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_40 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_41 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_41 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_41 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_41 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_41 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_42 : FiniteInitTree4 := .split 2 ⟨true, 23, 64⟩ ft_BN_40 ft_BN_41

theorem fok_BN_42 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_42 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_40 fok_BN_41

theorem fxok_BN_42 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_42 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 64⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 64⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_40 fxok_BN_41

@[expose] def ft_BN_43 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_43 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_43 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_43 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_43 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_44 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_42 ft_BN_43

theorem fok_BN_44 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_44 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_42 fok_BN_43

theorem fxok_BN_44 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_44 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_42 fxok_BN_43

@[expose] def ft_BN_45 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 4000000⟩ (.split 2 ⟨true, 23, 64⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) (.split 2 ⟨true, 23, 64⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1967391, 4000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafEmpty .leafEmpty)))))

theorem fok_BN_45 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_45 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_45 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_45 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_46 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_44 ft_BN_45

theorem fok_BN_46 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_46 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_44 fok_BN_45

theorem fxok_BN_46 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_46 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_44 fxok_BN_45

@[expose] def ft_BN_47 : FiniteInitTree4 := .split 2 ⟨true, 69, 160⟩ ft_BN_39 ft_BN_46

theorem fok_BN_47 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_47 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_39 fok_BN_46

theorem fxok_BN_47 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_47 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 69, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 160⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_39 fxok_BN_46

@[expose] def ft_BN_48 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_38 ft_BN_47

theorem fok_BN_48 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_48 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_38 fok_BN_47

theorem fxok_BN_48 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_48 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_38 fxok_BN_47

@[expose] def ft_BN_49 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_31 ft_BN_48

theorem fok_BN_49 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_49 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_31 fok_BN_48

theorem fxok_BN_49 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_49 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 40⟩, gu := ⟨true, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_31 fxok_BN_48

end BerryEsseen.Data.Finite12To14.Floor12

end
