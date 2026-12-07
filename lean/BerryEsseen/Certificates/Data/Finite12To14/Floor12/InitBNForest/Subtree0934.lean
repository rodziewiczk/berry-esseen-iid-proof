module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 934. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_872 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 8000000⟩ (.split 2 ⟨false, 23, 128⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk (.split 2 ⟨false, 23, 128⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk)))

theorem fok_BN_872 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_872 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_872 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_872 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_873 : FiniteInitTree4 :=
  (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty (.split 2 ⟨false, 161, 640⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 1902173, 4000000⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk)))

theorem fok_BN_873 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_873 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_873 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_873 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_874 : FiniteInitTree4 := .split 2 ⟨false, 69, 320⟩ ft_BN_872 ft_BN_873

theorem fok_BN_874 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_874 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_872 fok_BN_873

theorem fxok_BN_874 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_874 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_872 fxok_BN_873

@[expose] def ft_BN_875 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_875 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_875 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_875 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_875 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_876 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_876 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_876 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_876 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_876 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_877 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_877 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_877 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_877 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_877 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_878 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_876 ft_BN_877

theorem fok_BN_878 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_878 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_876 fok_BN_877

theorem fxok_BN_878 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_878 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_876 fxok_BN_877

@[expose] def ft_BN_879 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_875 ft_BN_878

theorem fok_BN_879 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_879 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_875 fok_BN_878

theorem fxok_BN_879 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_879 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_875 fxok_BN_878

@[expose] def ft_BN_880 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafOk)

theorem fok_BN_880 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_880 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_880 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_880 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_881 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_881 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_881 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_881 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_881 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_882 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafEmpty .leafOk))))

theorem fok_BN_882 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_882 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_882 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_882 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_883 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_881 ft_BN_882

theorem fok_BN_883 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_883 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_881 fok_BN_882

theorem fxok_BN_883 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_883 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_881 fxok_BN_882

@[expose] def ft_BN_884 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_880 ft_BN_883

theorem fok_BN_884 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_884 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_880 fok_BN_883

theorem fxok_BN_884 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_884 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_880 fxok_BN_883

@[expose] def ft_BN_885 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_879 ft_BN_884

theorem fok_BN_885 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_885 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_879 fok_BN_884

theorem fxok_BN_885 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_885 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_879 fxok_BN_884

@[expose] def ft_BN_886 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 3200000⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_886 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_886 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_886 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_886 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_887 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ .leafEmpty (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 207, 1280⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_887 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_887 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_887 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_887 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_888 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk) (.split 2 ⟨false, 253, 1280⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_888 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_888 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_888 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_888 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_889 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_887 ft_BN_888

theorem fok_BN_889 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_889 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_887 fok_BN_888

theorem fxok_BN_889 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_889 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_887 fxok_BN_888

@[expose] def ft_BN_890 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_886 ft_BN_889

theorem fok_BN_890 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_890 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_886 fok_BN_889

theorem fxok_BN_890 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_890 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_886 fxok_BN_889

@[expose] def ft_BN_891 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ .leafOk .leafOk)

theorem fok_BN_891 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_891 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_891 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_891 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_892 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_892 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_892 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_892 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_892 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_893 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 253, 1280⟩ .leafOk .leafOk))) (.split 3 ⟨false, 767391, 1600000⟩ .leafOk .leafOk))

theorem fok_BN_893 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_893 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_893 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_893 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_894 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_892 ft_BN_893

theorem fok_BN_894 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_894 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_892 fok_BN_893

theorem fxok_BN_894 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_894 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_892 fxok_BN_893

@[expose] def ft_BN_895 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_891 ft_BN_894

theorem fok_BN_895 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_895 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_891 fok_BN_894

theorem fxok_BN_895 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_895 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_891 fxok_BN_894

@[expose] def ft_BN_896 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_890 ft_BN_895

theorem fok_BN_896 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_896 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_890 fok_BN_895

theorem fxok_BN_896 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_896 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_890 fxok_BN_895

@[expose] def ft_BN_897 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_885 ft_BN_896

theorem fok_BN_897 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_897 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_885 fok_BN_896

theorem fxok_BN_897 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_897 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_885 fxok_BN_896

@[expose] def ft_BN_898 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 640⟩ .leafOk .leafOk)

theorem fok_BN_898 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_898 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_898 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_898 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_899 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_899 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_899 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_899 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_899 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_900 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_900 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_900 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_900 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_900 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_901 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_899 ft_BN_900

theorem fok_BN_901 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_901 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_899 fok_BN_900

theorem fxok_BN_901 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_901 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_899 fxok_BN_900

@[expose] def ft_BN_902 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_898 ft_BN_901

theorem fok_BN_902 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_902 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_898 fok_BN_901

theorem fxok_BN_902 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_902 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_898 fxok_BN_901

@[expose] def ft_BN_903 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 8000000⟩ .leafOk (.split 2 ⟨false, 161, 640⟩ (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 767391, 1600000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 767391, 1600000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk)))

theorem fok_BN_903 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_903 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_903 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_903 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_904 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_902 ft_BN_903

theorem fok_BN_904 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_904 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_902 fok_BN_903

theorem fxok_BN_904 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_904 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_902 fxok_BN_903

@[expose] def ft_BN_905 : FiniteInitTree4 :=
  (.split 2 ⟨false, 161, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk)

theorem fok_BN_905 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_905 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_905 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_905 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_906 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 299, 1280⟩ .leafOk .leafOk)) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_906 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_906 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_906 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_906 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_907 : FiniteInitTree4 :=
  (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 3771737, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk (.split 2 ⟨false, 69, 256⟩ (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 1502173, 3200000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 183, 160⟩ .leafOk (.split 3 ⟨false, 1502173, 3200000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)))

theorem fok_BN_907 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_907 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_907 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_907 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_908 : FiniteInitTree4 := .split 2 ⟨false, 161, 640⟩ ft_BN_906 ft_BN_907

theorem fok_BN_908 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_908 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_906 fok_BN_907

theorem fxok_BN_908 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_908 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 161, 640⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 161, 640⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_906 fxok_BN_907

@[expose] def ft_BN_909 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_905 ft_BN_908

theorem fok_BN_909 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_909 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_905 fok_BN_908

theorem fxok_BN_909 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_909 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_905 fxok_BN_908

@[expose] def ft_BN_910 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 161, 640⟩ .leafOk .leafOk) (.split 2 ⟨false, 161, 640⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk)))

theorem fok_BN_910 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_910 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_910 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_910 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_911 : FiniteInitTree4 := .split 3 ⟨false, 1902173, 4000000⟩ ft_BN_909 ft_BN_910

theorem fok_BN_911 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_911 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_909 fok_BN_910

theorem fxok_BN_911 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_911 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_909 fxok_BN_910

@[expose] def ft_BN_912 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_904 ft_BN_911

theorem fok_BN_912 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_912 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_904 fok_BN_911

theorem fxok_BN_912 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_912 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_904 fxok_BN_911

@[expose] def ft_BN_913 : FiniteInitTree4 := .split 2 ⟨false, 69, 320⟩ ft_BN_897 ft_BN_912

theorem fok_BN_913 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_913 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_897 fok_BN_912

theorem fxok_BN_913 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_913 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_897 fxok_BN_912

@[expose] def ft_BN_914 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ ft_BN_874 ft_BN_913

theorem fok_BN_914 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_914 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_874 fok_BN_913

theorem fxok_BN_914 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_914 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_874 fxok_BN_913

@[expose] def ft_BN_915 : FiniteInitTree4 :=
  (.split 2 ⟨false, 69, 320⟩ (.split 0 ⟨false, 9, 8⟩ .leafOk (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 9, 8⟩ (.split 3 ⟨false, 1967391, 4000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 307221, 8000000⟩ .leafEmpty .leafOk) .leafOk)))

theorem fok_BN_915 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_915 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_915 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_915 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_916 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafOk)

theorem fok_BN_916 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_916 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_916 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_916 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_917 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_917 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_917 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_917 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_917 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_918 : FiniteInitTree4 :=
  (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_918 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_918 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_918 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_918 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_919 : FiniteInitTree4 := .split 2 ⟨false, 23, 128⟩ ft_BN_917 ft_BN_918

theorem fok_BN_919 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_919 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_917 fok_BN_918

theorem fxok_BN_919 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_919 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 128⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 128⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_917 fxok_BN_918

@[expose] def ft_BN_920 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_916 ft_BN_919

theorem fok_BN_920 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_920 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_916 fok_BN_919

theorem fxok_BN_920 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_920 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_916 fxok_BN_919

@[expose] def ft_BN_921 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 23, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 23, 128⟩ .leafEmpty (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3967391, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) .leafEmpty) .leafOk)))

theorem fok_BN_921 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_921 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_921 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_921 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_922 : FiniteInitTree4 := .split 3 ⟨false, 1967391, 4000000⟩ ft_BN_920 ft_BN_921

theorem fok_BN_922 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_922 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_920 fok_BN_921

theorem fxok_BN_922 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_922 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_920 fxok_BN_921

@[expose] def ft_BN_923 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ (.split 0 ⟨false, 91, 80⟩ .leafOk .leafOk) .leafOk)

theorem fok_BN_923 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_923 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_923 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_923 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_924 : FiniteInitTree4 :=
  (.split 2 ⟨false, 23, 128⟩ (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) .leafOk) (.split 0 ⟨false, 91, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 2150547, 16000000⟩ .leafOk .leafEmpty)) .leafOk))

theorem fok_BN_924 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_924 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_924 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_924 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_925 : FiniteInitTree4 := .split 1 ⟨false, 921663, 8000000⟩ ft_BN_923 ft_BN_924

theorem fok_BN_925 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_925 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_923 fok_BN_924

theorem fxok_BN_925 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ } ft_BN_925 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 921663, 8000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 8000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_923 fxok_BN_924

@[expose] def ft_BN_926 : FiniteInitTree4 :=
  (.split 1 ⟨false, 921663, 8000000⟩ (.split 2 ⟨false, 23, 128⟩ .leafOk .leafOk) (.split 2 ⟨false, 23, 128⟩ .leafEmpty (.split 0 ⟨false, 91, 80⟩ .leafOk .leafEmpty)))

theorem fok_BN_926 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_926 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_926 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ } ft_BN_926 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_927 : FiniteInitTree4 := .split 3 ⟨false, 1967391, 4000000⟩ ft_BN_925 ft_BN_926

theorem fok_BN_927 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_927 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_925 fok_BN_926

theorem fxok_BN_927 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_927 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1967391, 4000000⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨1967391, 4000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_925 fxok_BN_926

@[expose] def ft_BN_928 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_922 ft_BN_927

theorem fok_BN_928 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_928 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_922 fok_BN_927

theorem fxok_BN_928 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_928 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_922 fxok_BN_927

@[expose] def ft_BN_929 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk (.split 2 ⟨false, 161, 640⟩ (.split 0 ⟨false, 89, 80⟩ (.split 3 ⟨false, 3902173, 8000000⟩ .leafOk .leafOk) .leafOk) (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk))) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk (.split 2 ⟨false, 161, 640⟩ (.split 0 ⟨false, 89, 80⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_929 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_929 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_929 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_929 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_930 : FiniteInitTree4 :=
  (.split 3 ⟨false, 1967391, 4000000⟩ (.split 1 ⟨false, 921663, 8000000⟩ .leafOk (.split 2 ⟨false, 161, 640⟩ .leafOk .leafOk)) (.split 1 ⟨false, 921663, 8000000⟩ .leafOk (.split 2 ⟨false, 161, 640⟩ .leafOk .leafOk)))

theorem fok_BN_930 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_930 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_930 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_930 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_931 : FiniteInitTree4 := .split 0 ⟨false, 9, 8⟩ ft_BN_929 ft_BN_930

theorem fok_BN_931 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_931 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_929 fok_BN_930

theorem fxok_BN_931 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_931 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨9, 8⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_929 fxok_BN_930

@[expose] def ft_BN_932 : FiniteInitTree4 := .split 2 ⟨false, 69, 320⟩ ft_BN_928 ft_BN_931

theorem fok_BN_932 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_932 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_928 fok_BN_931

theorem fxok_BN_932 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_932 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 69, 320⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 69, 320⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_928 fxok_BN_931

@[expose] def ft_BN_933 : FiniteInitTree4 := .split 1 ⟨false, 307221, 4000000⟩ ft_BN_915 ft_BN_932

theorem fok_BN_933 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_933 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_915 fok_BN_932

theorem fxok_BN_933 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ } ft_BN_933 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 4000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 4000000⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_915 fxok_BN_932

@[expose] def ft_BN_934 : FiniteInitTree4 := .split 3 ⟨false, 967391, 2000000⟩ ft_BN_914 ft_BN_933

theorem fok_BN_934 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_934 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_914 fok_BN_933

theorem fxok_BN_934 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨1, 2⟩ } ft_BN_934 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 0, 1⟩, bu := ⟨false, 307221, 2000000⟩, gl := ⟨false, 23, 160⟩, gu := ⟨false, 23, 80⟩, ml := ⟨967391, 2000000⟩, mu := ⟨1, 2⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_914 fxok_BN_933

end BerryEsseen.Data.Finite12To14.Floor12

end
