module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_0 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_0 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_0 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_0 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_0 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_1 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty (.split 3 ⟨false, 902173, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafEmpty (.split 0 ⟨false, 9, 8⟩ .leafEmpty .leafOk)) .leafEmpty))) .leafEmpty)

theorem fok_BN_1 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_1 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_1 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2 : FiniteInitTree4 :=
  (.split 1 ⟨true, 307221, 2000000⟩ (.split 2 ⟨true, 23, 32⟩ .leafEmpty (.split 3 ⟨false, 967391, 2000000⟩ (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨true, 921663, 4000000⟩ (.split 2 ⟨true, 207, 320⟩ .leafOk (.split 0 ⟨false, 9, 8⟩ .leafOk .leafOk)) .leafEmpty))) .leafEmpty)

theorem fok_BN_2 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_2 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_2 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_3 : FiniteInitTree4 := .split 3 ⟨false, 467391, 1000000⟩ ft_BN_1 ft_BN_2

theorem fok_BN_3 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_3 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_1 fok_BN_2

theorem fxok_BN_3 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_3 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_1 fxok_BN_2

@[expose] def ft_BN_4 : FiniteInitTree4 := .split 2 ⟨true, 69, 80⟩ ft_BN_0 ft_BN_3

theorem fok_BN_4 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_4 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_0 fok_BN_3

theorem fxok_BN_4 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ } ft_BN_4 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 23, 20⟩, gu := ⟨true, 69, 80⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨true, 307221, 1000000⟩, bu := ⟨false, 0, 1⟩, gl := ⟨true, 69, 80⟩, gu := ⟨true, 23, 40⟩, ml := ⟨217391, 500000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_0 fxok_BN_3

end BerryEsseen.Data.Finite12To14.Floor12

end
