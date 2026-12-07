module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 134. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_50 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 902173, 2000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk) .leafEmpty))) .leafEmpty)

theorem fok_BN_50 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_50 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_50 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_50 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_51 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 161, 640⟩ .leafOk .leafEmpty) (.split 2 ⟨true, 161, 640⟩ .leafOk .leafOk)))

theorem fok_BN_51 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_51 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_51 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_51 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_52 : FiniteInitTree4 :=
  (.split 2 ⟨true, 161, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty .leafOk) .leafEmpty)

theorem fok_BN_52 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 921663, 8000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_52 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_52 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 921663, 8000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_52 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_53 : FiniteInitTree4 :=
  (.split 2 ⟨true, 161, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 307221, 3200000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 3200000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 3200000⟩ .leafOk .leafOk))))

theorem fok_BN_53 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 8000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_53 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_53 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 8000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_53 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_54 : FiniteInitTree4 := .split 1 ⟨true, 921663, 8000000⟩ ft_BN_52 ft_BN_53

theorem fok_BN_54 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_54 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 921663, 8000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 8000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_52 fok_BN_53

theorem fxok_BN_54 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_54 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 921663, 8000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 921663, 8000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_52 fxok_BN_53

@[expose] def ft_BN_55 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 161, 640⟩ .leafOk .leafOk) (.split 2 ⟨true, 161, 640⟩ .leafOk .leafOk))

theorem fok_BN_55 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_55 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_55 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_55 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_56 : FiniteInitTree4 := .split 3 ⟨false, 1771737, 4000000⟩ ft_BN_54 ft_BN_55

theorem fok_BN_56 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_56 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_54 fok_BN_55

theorem fxok_BN_56 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_56 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_54 fxok_BN_55

@[expose] def ft_BN_57 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_51 ft_BN_56

theorem fok_BN_57 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_57 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_51 fok_BN_56

theorem fxok_BN_57 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_57 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_51 fxok_BN_56

@[expose] def ft_BN_58 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 23, 128⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafEmpty .leafOk))))

theorem fok_BN_58 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_58 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_58 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_58 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_59 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 23, 128⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 3200000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 307221, 3200000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 307221, 3200000⟩ .leafEmpty .leafOk)))))

theorem fok_BN_59 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_59 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_59 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_59 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_60 : FiniteInitTree4 :=
  (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 23, 128⟩ .leafOk .leafOk))

theorem fok_BN_60 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_60 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_60 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_60 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_61 : FiniteInitTree4 := .split 3 ⟨false, 1771737, 4000000⟩ ft_BN_59 ft_BN_60

theorem fok_BN_61 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_61 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_59 fok_BN_60

theorem fxok_BN_61 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_61 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_59 fxok_BN_60

@[expose] def ft_BN_62 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_58 ft_BN_61

theorem fok_BN_62 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_62 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_58 fok_BN_61

theorem fxok_BN_62 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_62 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_58 fxok_BN_61

@[expose] def ft_BN_63 : FiniteInitTree4 := .split 2 ⟨true, 69, 320⟩ ft_BN_57 ft_BN_62

theorem fok_BN_63 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_63 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_57 fok_BN_62

theorem fxok_BN_63 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_63 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_57 fxok_BN_62

@[expose] def ft_BN_64 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 1771737, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 23, 128⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_64 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_64 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_64 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_64 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_65 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_63 ft_BN_64

theorem fok_BN_65 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_65 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_63 fok_BN_64

theorem fxok_BN_65 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_65 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_63 fxok_BN_64

@[expose] def ft_BN_66 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 161, 640⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 161, 640⟩ .leafOk .leafOk) .leafOk)) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 161, 640⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ (.split 2 ⟨true, 161, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_66 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_66 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_66 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_66 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_67 : FiniteInitTree4 :=
  (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 23, 128⟩ .leafOk (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk (.split 2 ⟨true, 23, 128⟩ .leafOk .leafOk)))

theorem fok_BN_67 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_67 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_67 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_67 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_68 : FiniteInitTree4 :=
  (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk (.split 2 ⟨true, 23, 128⟩ .leafOk .leafOk)) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk (.split 2 ⟨true, 23, 128⟩ .leafOk .leafOk)))

theorem fok_BN_68 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_68 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_68 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_68 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_69 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_67 ft_BN_68

theorem fok_BN_69 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_69 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_67 fok_BN_68

theorem fxok_BN_69 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_69 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_67 fxok_BN_68

@[expose] def ft_BN_70 : FiniteInitTree4 := .split 2 ⟨true, 69, 320⟩ ft_BN_66 ft_BN_69

theorem fok_BN_70 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_70 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_66 fok_BN_69

theorem fxok_BN_70 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_70 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_66 fxok_BN_69

@[expose] def ft_BN_71 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_71 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_71 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_71 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_71 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_72 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_72 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_72 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_72 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_72 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_73 : FiniteInitTree4 := .split 2 ⟨true, 69, 320⟩ ft_BN_71 ft_BN_72

theorem fok_BN_73 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_73 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_71 fok_BN_72

theorem fxok_BN_73 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_73 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_71 fxok_BN_72

@[expose] def ft_BN_74 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_70 ft_BN_73

theorem fok_BN_74 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_74 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_70 fok_BN_73

theorem fxok_BN_74 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_74 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_70 fxok_BN_73

@[expose] def ft_BN_75 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_65 ft_BN_74

theorem fok_BN_75 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_75 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_65 fok_BN_74

theorem fxok_BN_75 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_75 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_65 fxok_BN_74

@[expose] def ft_BN_76 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafEmpty (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 69, 640⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_76 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_76 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_76 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_76 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_77 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1771737, 4000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 69, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3576083, 8000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 3576083, 8000000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk) .leafOk))) .leafOk))

theorem fok_BN_77 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_77 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_77 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_77 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_78 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 702173, 1600000⟩ .leafEmpty (.split 1 ⟨true, 921663, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_78 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 69, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_78 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_78 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 69, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_78 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_79 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 702173, 1600000⟩ .leafEmpty (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty (.split 2 ⟨true, 23, 256⟩ .leafOk (.split 0 ⟨false, 183, 160⟩ .leafOk .leafOk))) (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk)))

theorem fok_BN_79 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 69, 640⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_79 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_79 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 69, 640⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_79 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_80 : FiniteInitTree4 := .split 2 ⟨true, 69, 640⟩ ft_BN_78 ft_BN_79

theorem fok_BN_80 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_80 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 69, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 69, 640⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_78 fok_BN_79

theorem fxok_BN_80 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_80 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 69, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 69, 640⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_78 fxok_BN_79

@[expose] def ft_BN_81 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 640⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_81 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_81 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_81 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_81 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_82 : FiniteInitTree4 := .split 1 ⟨true, 307221, 8000000⟩ ft_BN_80 ft_BN_81

theorem fok_BN_82 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_82 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_80 fok_BN_81

theorem fxok_BN_82 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_82 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_80 fxok_BN_81

@[expose] def ft_BN_83 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 69, 640⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3576083, 8000000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk)) .leafOk)

theorem fok_BN_83 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_83 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_83 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_83 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_84 : FiniteInitTree4 := .split 3 ⟨false, 1771737, 4000000⟩ ft_BN_82 ft_BN_83

theorem fok_BN_84 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_84 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_82 fok_BN_83

theorem fxok_BN_84 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_84 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_82 fxok_BN_83

@[expose] def ft_BN_85 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_77 ft_BN_84

theorem fok_BN_85 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_85 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_77 fok_BN_84

theorem fxok_BN_85 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_85 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_77 fxok_BN_84

@[expose] def ft_BN_86 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_86 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_86 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_86 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_86 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_87 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafEmpty (.split 3 ⟨false, 3576083, 8000000⟩ .leafEmpty (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_87 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_87 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_87 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_87 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_88 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3576083, 8000000⟩ .leafEmpty (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 3576083, 8000000⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_88 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_88 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_88 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_88 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_89 : FiniteInitTree4 := .split 1 ⟨true, 307221, 8000000⟩ ft_BN_87 ft_BN_88

theorem fok_BN_89 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_89 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_87 fok_BN_88

theorem fxok_BN_89 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_89 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_87 fxok_BN_88

@[expose] def ft_BN_90 : FiniteInitTree4 := .split 3 ⟨false, 1771737, 4000000⟩ ft_BN_86 ft_BN_89

theorem fok_BN_90 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_90 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_86 fok_BN_89

theorem fxok_BN_90 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_90 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_86 fxok_BN_89

@[expose] def ft_BN_91 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafEmpty (.split 3 ⟨false, 702173, 1600000⟩ .leafEmpty (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_91 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_91 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_91 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_91 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_92 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ .leafOk (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk (.split 2 ⟨true, 69, 1280⟩ .leafOk (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 6989121, 16000000⟩ (.split 1 ⟨true, 307221, 32000000⟩ .leafOk .leafEmpty) .leafOk)))) .leafOk))

theorem fok_BN_92 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨true, 23, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_92 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_92 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨true, 23, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_92 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_93 : FiniteInitTree4 :=
  (.split 3 ⟨false, 702173, 1600000⟩ .leafEmpty (.split 1 ⟨true, 307221, 16000000⟩ (.split 2 ⟨true, 23, 1280⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_93 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_93 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_93 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_93 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_94 : FiniteInitTree4 :=
  (.split 3 ⟨false, 702173, 1600000⟩ (.split 1 ⟨true, 307221, 16000000⟩ (.split 2 ⟨true, 23, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨true, 23, 1280⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 6989121, 16000000⟩ (.split 1 ⟨true, 307221, 32000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 6989121, 16000000⟩ (.split 1 ⟨true, 307221, 32000000⟩ .leafOk .leafOk) .leafOk)))) .leafOk)

theorem fok_BN_94 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_94 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_94 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_94 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_95 : FiniteInitTree4 := .split 0 ⟨false, 91, 80⟩ ft_BN_93 ft_BN_94

theorem fok_BN_95 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_95 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_93 fok_BN_94

theorem fxok_BN_95 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_95 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨91, 80⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_93 fxok_BN_94

@[expose] def ft_BN_96 : FiniteInitTree4 := .split 2 ⟨true, 23, 640⟩ ft_BN_92 ft_BN_95

theorem fok_BN_96 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_96 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨true, 23, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_92 fok_BN_95

theorem fxok_BN_96 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_96 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨true, 23, 640⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 640⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_92 fxok_BN_95

@[expose] def ft_BN_97 : FiniteInitTree4 := .split 1 ⟨true, 307221, 8000000⟩ ft_BN_91 ft_BN_96

theorem fok_BN_97 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_97 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_91 fok_BN_96

theorem fxok_BN_97 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ } ft_BN_97 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨true, 307221, 8000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 8000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_91 fxok_BN_96

@[expose] def ft_BN_98 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 23, 640⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3576083, 8000000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 3576083, 8000000⟩ .leafOk .leafOk)) .leafEmpty) (.split 2 ⟨true, 23, 640⟩ .leafOk (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3576083, 8000000⟩ (.split 1 ⟨true, 307221, 16000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 3576083, 8000000⟩ .leafOk .leafOk))))

theorem fok_BN_98 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_98 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_98 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_98 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_99 : FiniteInitTree4 := .split 3 ⟨false, 1771737, 4000000⟩ ft_BN_97 ft_BN_98

theorem fok_BN_99 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_99 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_97 fok_BN_98

theorem fxok_BN_99 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_99 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1771737, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨1771737, 4000000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_97 fxok_BN_98

@[expose] def ft_BN_100 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_90 ft_BN_99

theorem fok_BN_100 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_100 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_90 fok_BN_99

theorem fxok_BN_100 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_100 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_90 fxok_BN_99

@[expose] def ft_BN_101 : FiniteInitTree4 := .split 2 ⟨true, 23, 320⟩ ft_BN_85 ft_BN_100

theorem fok_BN_101 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_101 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_85 fok_BN_100

theorem fxok_BN_101 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_101 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_85 fxok_BN_100

@[expose] def ft_BN_102 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_76 ft_BN_101

theorem fok_BN_102 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_102 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_76 fok_BN_101

theorem fxok_BN_102 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ } ft_BN_102 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_76 fxok_BN_101

@[expose] def ft_BN_103 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 69, 640⟩ .leafOk .leafEmpty)) (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 69, 640⟩ .leafOk .leafEmpty))) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 69, 640⟩ .leafOk .leafEmpty)) (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty (.split 2 ⟨true, 69, 640⟩ .leafOk .leafOk))))

theorem fok_BN_103 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_103 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_103 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_103 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_104 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_104 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_104 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_104 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_104 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_105 : FiniteInitTree4 := .split 2 ⟨true, 23, 320⟩ ft_BN_103 ft_BN_104

theorem fok_BN_105 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_105 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_103 fok_BN_104

theorem fxok_BN_105 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_105 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_103 fxok_BN_104

@[expose] def ft_BN_106 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 69, 640⟩ .leafOk (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk)) .leafOk) .leafOk) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 69, 640⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_106 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_106 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_106 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_106 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_107 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 23, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk (.split 3 ⟨false, 3641301, 8000000⟩ (.split 1 ⟨true, 921663, 16000000⟩ .leafEmpty .leafOk) .leafOk)) .leafEmpty) .leafOk) .leafOk) (.split 3 ⟨false, 367391, 800000⟩ (.split 1 ⟨true, 307221, 8000000⟩ (.split 2 ⟨true, 23, 640⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_107 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_107 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_107 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_107 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_108 : FiniteInitTree4 := .split 2 ⟨true, 23, 320⟩ ft_BN_106 ft_BN_107

theorem fok_BN_108 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_108 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_106 fok_BN_107

theorem fxok_BN_108 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_108 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨true, 23, 320⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 320⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_106 fxok_BN_107

@[expose] def ft_BN_109 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_105 ft_BN_108

theorem fok_BN_109 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_109 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_105 fok_BN_108

theorem fxok_BN_109 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_109 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_105 fxok_BN_108

@[expose] def ft_BN_110 : FiniteInitTree4 := .split 3 ⟨false, 902173, 2000000⟩ ft_BN_102 ft_BN_109

theorem fok_BN_110 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_110 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_102 fok_BN_109

theorem fxok_BN_110 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_110 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨902173, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨902173, 2000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_102 fxok_BN_109

@[expose] def ft_BN_111 : FiniteInitTree4 := .split 2 ⟨true, 23, 160⟩ ft_BN_75 ft_BN_110

theorem fok_BN_111 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_111 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_75 fok_BN_110

theorem fxok_BN_111 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_111 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_75 fxok_BN_110

@[expose] def ft_BN_112 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_50 ft_BN_111

theorem fok_BN_112 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_112 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_50 fok_BN_111

theorem fxok_BN_112 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_112 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_50 fxok_BN_111

@[expose] def ft_BN_113 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 160⟩ (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) .leafEmpty)) (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafEmpty)))) .leafEmpty)

theorem fok_BN_113 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_113 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_113 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_113 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_114 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_114 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_114 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_114 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_114 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_115 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_115 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_115 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_115 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_115 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_116 : FiniteInitTree4 := .split 2 ⟨true, 69, 320⟩ ft_BN_114 ft_BN_115

theorem fok_BN_116 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_116 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_114 fok_BN_115

theorem fxok_BN_116 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_116 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_114 fxok_BN_115

@[expose] def ft_BN_117 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_117 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_117 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_117 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_117 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_118 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_118 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_118 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_118 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_118 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_119 : FiniteInitTree4 := .split 2 ⟨true, 69, 320⟩ ft_BN_117 ft_BN_118

theorem fok_BN_119 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_119 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_117 fok_BN_118

theorem fxok_BN_119 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_119 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 320⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_117 fxok_BN_118

@[expose] def ft_BN_120 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_116 ft_BN_119

theorem fok_BN_120 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_120 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_116 fok_BN_119

theorem fxok_BN_120 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_120 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_116 fxok_BN_119

@[expose] def ft_BN_121 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ .leafOk .leafOk) .leafOk) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafOk .leafOk) .leafOk) .leafOk))

theorem fok_BN_121 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_121 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_121 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_121 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_122 : FiniteInitTree4 :=
  (.split 2 ⟨true, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

theorem fok_BN_122 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_122 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_122 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_122 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_123 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_121 ft_BN_122

theorem fok_BN_123 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_123 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_121 fok_BN_122

theorem fxok_BN_123 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_123 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_121 fxok_BN_122

@[expose] def ft_BN_124 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_120 ft_BN_123

theorem fok_BN_124 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_124 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_120 fok_BN_123

theorem fxok_BN_124 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_124 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_120 fxok_BN_123

@[expose] def ft_BN_125 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 921663, 8000000⟩ .leafEmpty .leafOk) .leafOk)) (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk))

theorem fok_BN_125 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_125 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_125 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_125 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_126 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ .leafOk (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk))))

theorem fok_BN_126 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_126 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_126 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_126 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_127 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_125 ft_BN_126

theorem fok_BN_127 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_127 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_125 fok_BN_126

theorem fxok_BN_127 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_127 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_125 fxok_BN_126

@[expose] def ft_BN_128 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk) (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk))

theorem fok_BN_128 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_128 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_128 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_128 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_129 : FiniteInitTree4 :=
  (.split 2 ⟨true, 23, 320⟩ (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨true, 307221, 8000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_129 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_129 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_129 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_129 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_130 : FiniteInitTree4 := .split 1 ⟨true, 307221, 4000000⟩ ft_BN_128 ft_BN_129

theorem fok_BN_130 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_130 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_128 fok_BN_129

theorem fxok_BN_130 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_130 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨true, 307221, 4000000⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 4000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_128 fxok_BN_129

@[expose] def ft_BN_131 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_127 ft_BN_130

theorem fok_BN_131 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_131 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_127 fok_BN_130

theorem fxok_BN_131 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_131 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_127 fxok_BN_130

@[expose] def ft_BN_132 : FiniteInitTree4 := .split 2 ⟨true, 23, 160⟩ ft_BN_124 ft_BN_131

theorem fok_BN_132 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_132 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_124 fok_BN_131

theorem fxok_BN_132 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_132 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨true, 23, 160⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 160⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_124 fxok_BN_131

@[expose] def ft_BN_133 : FiniteInitTree4 := .split 1 ⟨true, 307221, 2000000⟩ ft_BN_113 ft_BN_132

theorem fok_BN_133 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_133 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_113 fok_BN_132

theorem fxok_BN_133 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_133 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨true, 307221, 2000000⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 2000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_113 fxok_BN_132

@[expose] def ft_BN_134 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_112 ft_BN_133

theorem fok_BN_134 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_134 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_112 fok_BN_133

theorem fxok_BN_134 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_134 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 80⟩, gu := ⟨false, 0, 1⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_112 fxok_BN_133

end BerryEsseen.Data.Finite12To14.Floor12

end
