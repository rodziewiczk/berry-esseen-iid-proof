module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 4207. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_4125 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 353, 320⟩ .leafEmpty .leafOk) .leafEmpty) (.split 2 ⟨false, 1311, 2560⟩ .leafOk (.split 0 ⟨false, 353, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafEmpty)) .leafOk))))

theorem fok_BN_4125 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4125 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4125 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4125 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4126 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk) .leafEmpty) (.split 2 ⟨false, 1311, 2560⟩ .leafOk (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) .leafOk))) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk .leafOk))

theorem fok_BN_4126 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4126 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4126 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4126 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4127 : FiniteInitTree4 := .split 0 ⟨false, 177, 160⟩ ft_BN_4125 ft_BN_4126

theorem fok_BN_4127 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4127 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4125 fok_BN_4126

theorem fxok_BN_4127 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4127 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4125 fxok_BN_4126

@[expose] def ft_BN_4128 : FiniteInitTree4 :=
  (.split 0 ⟨false, 177, 160⟩ .leafEmpty (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 71, 64⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)) (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafEmpty))))

theorem fok_BN_4128 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4128 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4128 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4128 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4129 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4127 ft_BN_4128

theorem fok_BN_4129 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4129 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4127 fok_BN_4128

theorem fxok_BN_4129 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4129 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4127 fxok_BN_4128

@[expose] def ft_BN_4130 : FiniteInitTree4 :=
  (.split 0 ⟨false, 177, 160⟩ .leafEmpty (.split 3 ⟨false, 7641301, 16000000⟩ .leafEmpty (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafEmpty (.split 0 ⟨false, 71, 64⟩ .leafOk .leafOk)) .leafEmpty)))

theorem fok_BN_4130 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4130 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4130 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4130 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4131 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_4131 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4131 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4131 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4131 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4132 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 71, 64⟩ .leafEmpty .leafOk) (.split 0 ⟨false, 71, 64⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_4132 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4132 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4132 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4132 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4133 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 71, 64⟩ .leafOk .leafOk) (.split 0 ⟨false, 71, 64⟩ .leafOk (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) .leafOk))) .leafEmpty)

theorem fok_BN_4133 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4133 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4133 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4133 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4134 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4132 ft_BN_4133

theorem fok_BN_4134 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4134 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4132 fok_BN_4133

theorem fxok_BN_4134 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4134 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4132 fxok_BN_4133

@[expose] def ft_BN_4135 : FiniteInitTree4 := .split 0 ⟨false, 177, 160⟩ ft_BN_4131 ft_BN_4134

theorem fok_BN_4135 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4135 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4131 fok_BN_4134

theorem fxok_BN_4135 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4135 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4131 fxok_BN_4134

@[expose] def ft_BN_4136 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4130 ft_BN_4135

theorem fok_BN_4136 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4136 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4130 fok_BN_4135

theorem fxok_BN_4136 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4136 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4130 fxok_BN_4135

@[expose] def ft_BN_4137 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4129 ft_BN_4136

theorem fok_BN_4137 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4137 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4129 fok_BN_4136

theorem fxok_BN_4137 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4137 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4129 fxok_BN_4136

@[expose] def ft_BN_4138 : FiniteInitTree4 :=
  (.split 0 ⟨false, 177, 160⟩ (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafOk .leafEmpty) (.split 2 ⟨false, 1311, 2560⟩ .leafOk (.split 0 ⟨false, 353, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk))) .leafOk) (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk (.split 2 ⟨false, 1311, 2560⟩ .leafOk .leafOk)) .leafOk))

theorem fok_BN_4138 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4138 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4138 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4138 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4139 : FiniteInitTree4 :=
  (.split 0 ⟨false, 177, 160⟩ (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 353, 320⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty .leafOk) .leafOk))

theorem fok_BN_4139 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4139 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4139 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4139 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4140 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4138 ft_BN_4139

theorem fok_BN_4140 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4140 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4138 fok_BN_4139

theorem fxok_BN_4140 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4140 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4138 fxok_BN_4139

@[expose] def ft_BN_4141 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafEmpty (.split 0 ⟨false, 353, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_4141 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4141 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4141 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4141 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4142 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 353, 320⟩ .leafOk (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 353, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)

theorem fok_BN_4142 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4142 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4142 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4142 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4143 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4141 ft_BN_4142

theorem fok_BN_4143 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4143 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4141 fok_BN_4142

theorem fxok_BN_4143 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4143 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4141 fxok_BN_4142

@[expose] def ft_BN_4144 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15380429, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15380429, 32000000⟩ .leafOk .leafOk) .leafOk)) .leafEmpty)

theorem fok_BN_4144 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4144 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4144 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4144 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4145 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15445647, 32000000⟩ .leafOk .leafOk) .leafOk)) .leafEmpty)

theorem fok_BN_4145 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4145 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4145 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4145 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4146 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4144 ft_BN_4145

theorem fok_BN_4146 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4146 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4144 fok_BN_4145

theorem fxok_BN_4146 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4146 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4144 fxok_BN_4145

@[expose] def ft_BN_4147 : FiniteInitTree4 := .split 0 ⟨false, 177, 160⟩ ft_BN_4143 ft_BN_4146

theorem fok_BN_4147 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4147 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4143 fok_BN_4146

theorem fxok_BN_4147 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4147 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4143 fxok_BN_4146

@[expose] def ft_BN_4148 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 353, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 353, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafEmpty) .leafOk))) .leafEmpty)

theorem fok_BN_4148 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4148 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4148 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4148 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4149 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 353, 320⟩ .leafOk .leafOk) (.split 0 ⟨false, 353, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafEmpty .leafOk) .leafOk) .leafOk)) (.split 2 ⟨false, 1357, 2560⟩ .leafEmpty (.split 0 ⟨false, 353, 320⟩ .leafEmpty (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_4149 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4149 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4149 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4149 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4150 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4148 ft_BN_4149

theorem fok_BN_4150 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4150 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4148 fok_BN_4149

theorem fxok_BN_4150 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4150 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4148 fxok_BN_4149

@[expose] def ft_BN_4151 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1357, 2560⟩ .leafEmpty (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15380429, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_4151 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4151 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4151 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4151 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4152 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 71, 64⟩ .leafEmpty .leafEmpty) (.split 0 ⟨false, 71, 64⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_4152 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4152 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4152 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4152 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4153 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4151 ft_BN_4152

theorem fok_BN_4153 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4153 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4151 fok_BN_4152

theorem fxok_BN_4153 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4153 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4151 fxok_BN_4152

@[expose] def ft_BN_4154 : FiniteInitTree4 := .split 0 ⟨false, 177, 160⟩ ft_BN_4150 ft_BN_4153

theorem fok_BN_4154 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4154 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4150 fok_BN_4153

theorem fxok_BN_4154 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4154 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨177, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨177, 160⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4150 fxok_BN_4153

@[expose] def ft_BN_4155 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4147 ft_BN_4154

theorem fok_BN_4155 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4155 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4147 fok_BN_4154

theorem fxok_BN_4155 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4155 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4147 fxok_BN_4154

@[expose] def ft_BN_4156 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4140 ft_BN_4155

theorem fok_BN_4156 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4156 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4140 fok_BN_4155

theorem fxok_BN_4156 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4156 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4140 fxok_BN_4155

@[expose] def ft_BN_4157 : FiniteInitTree4 := .split 3 ⟨false, 767391, 1600000⟩ ft_BN_4137 ft_BN_4156

theorem fok_BN_4157 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4157 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4137 fok_BN_4156

theorem fxok_BN_4157 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4157 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4137 fxok_BN_4156

@[expose] def ft_BN_4158 : FiniteInitTree4 :=
  (.split 2 ⟨false, 667, 1280⟩ (.split 0 ⟨false, 179, 160⟩ (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk .leafOk) (.split 1 ⟨false, 307221, 1280000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 7641301, 16000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 179, 160⟩ (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafEmpty (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafEmpty)) .leafOk) .leafOk))

theorem fok_BN_4158 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4158 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4158 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4158 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4159 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7641301, 16000000⟩ (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafEmpty (.split 0 ⟨false, 357, 320⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 357, 320⟩ .leafEmpty (.split 3 ⟨false, 15315211, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 357, 320⟩ .leafOk .leafOk)) .leafEmpty))

theorem fok_BN_4159 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4159 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4159 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4159 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4160 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 359, 320⟩ .leafEmpty (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)

theorem fok_BN_4160 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4160 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4160 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4160 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4161 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 359, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4161 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4161 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4161 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4161 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4162 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4160 ft_BN_4161

theorem fok_BN_4162 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4162 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4160 fok_BN_4161

theorem fxok_BN_4162 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4162 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4160 fxok_BN_4161

@[expose] def ft_BN_4163 : FiniteInitTree4 := .split 0 ⟨false, 179, 160⟩ ft_BN_4159 ft_BN_4162

theorem fok_BN_4163 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4163 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4159 fok_BN_4162

theorem fxok_BN_4163 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4163 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4159 fxok_BN_4162

@[expose] def ft_BN_4164 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 357, 320⟩ .leafOk (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 357, 320⟩ .leafOk (.split 3 ⟨false, 15249993, 32000000⟩ .leafOk .leafOk))) .leafEmpty)

theorem fok_BN_4164 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4164 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4164 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4164 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4165 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk) (.split 2 ⟨false, 1357, 2560⟩ .leafEmpty (.split 0 ⟨false, 357, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))))

theorem fok_BN_4165 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4165 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4165 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4165 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4166 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4164 ft_BN_4165

theorem fok_BN_4166 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4166 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4164 fok_BN_4165

theorem fxok_BN_4166 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4166 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4164 fxok_BN_4165

@[expose] def ft_BN_4167 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty .leafOk)) .leafOk)) (.split 0 ⟨false, 359, 320⟩ .leafOk .leafOk))

theorem fok_BN_4167 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4167 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4167 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4167 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4168 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafEmpty (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_4168 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4168 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4168 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4168 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4169 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4167 ft_BN_4168

theorem fok_BN_4169 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4169 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4167 fok_BN_4168

theorem fxok_BN_4169 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_4169 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4167 fxok_BN_4168

@[expose] def ft_BN_4170 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4170 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4170 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4170 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4170 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4171 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 359, 320⟩ .leafEmpty (.split 3 ⟨false, 15315211, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty))))

theorem fok_BN_4171 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4171 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4171 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4171 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4172 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4170 ft_BN_4171

theorem fok_BN_4172 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4172 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4170 fok_BN_4171

theorem fxok_BN_4172 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4172 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4170 fxok_BN_4171

@[expose] def ft_BN_4173 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_4169 ft_BN_4172

theorem fok_BN_4173 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4173 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4169 fok_BN_4172

theorem fxok_BN_4173 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4173 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4169 fxok_BN_4172

@[expose] def ft_BN_4174 : FiniteInitTree4 := .split 0 ⟨false, 179, 160⟩ ft_BN_4166 ft_BN_4173

theorem fok_BN_4174 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4174 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4166 fok_BN_4173

theorem fxok_BN_4174 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4174 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4166 fxok_BN_4173

@[expose] def ft_BN_4175 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4163 ft_BN_4174

theorem fok_BN_4175 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4175 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4163 fok_BN_4174

theorem fxok_BN_4175 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4175 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4163 fxok_BN_4174

@[expose] def ft_BN_4176 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4158 ft_BN_4175

theorem fok_BN_4176 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4176 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4158 fok_BN_4175

theorem fxok_BN_4176 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_4176 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4158 fxok_BN_4175

@[expose] def ft_BN_4177 : FiniteInitTree4 :=
  (.split 2 ⟨false, 667, 1280⟩ (.split 0 ⟨false, 179, 160⟩ (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 7706519, 16000000⟩ (.split 1 ⟨false, 307221, 1280000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 179, 160⟩ .leafOk .leafOk))

theorem fok_BN_4177 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4177 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4177 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4177 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4178 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 357, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 357, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4178 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4178 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4178 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4178 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4179 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 357, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 357, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4179 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4179 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4179 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4179 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4180 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4178 ft_BN_4179

theorem fok_BN_4180 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4180 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4178 fok_BN_4179

theorem fxok_BN_4180 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4180 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4178 fxok_BN_4179

@[expose] def ft_BN_4181 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 359, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4181 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4181 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4181 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4181 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4182 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 359, 320⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_4182 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4182 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4182 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4182 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4183 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4181 ft_BN_4182

theorem fok_BN_4183 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4183 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4181 fok_BN_4182

theorem fxok_BN_4183 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4183 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4181 fxok_BN_4182

@[expose] def ft_BN_4184 : FiniteInitTree4 := .split 0 ⟨false, 179, 160⟩ ft_BN_4180 ft_BN_4183

theorem fok_BN_4184 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4184 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4180 fok_BN_4183

theorem fxok_BN_4184 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4184 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4180 fxok_BN_4183

@[expose] def ft_BN_4185 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4185 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4185 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4185 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4185 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4186 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 357, 320⟩ .leafEmpty (.split 3 ⟨false, 15380429, 32000000⟩ .leafEmpty (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 357, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty))))

theorem fok_BN_4186 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4186 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4186 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4186 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4187 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4185 ft_BN_4186

theorem fok_BN_4187 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4187 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4185 fok_BN_4186

theorem fxok_BN_4187 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4187 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4185 fxok_BN_4186

@[expose] def ft_BN_4188 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4188 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4188 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4188 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4188 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4189 : FiniteInitTree4 :=
  (.split 0 ⟨false, 357, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) .leafEmpty))

theorem fok_BN_4189 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4189 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4189 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4189 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4190 : FiniteInitTree4 :=
  (.split 0 ⟨false, 357, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_4190 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4190 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4190 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4190 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4191 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_4189 ft_BN_4190

theorem fok_BN_4191 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4191 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4189 fok_BN_4190

theorem fxok_BN_4191 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4191 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4189 fxok_BN_4190

@[expose] def ft_BN_4192 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4188 ft_BN_4191

theorem fok_BN_4192 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4192 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4188 fok_BN_4191

theorem fxok_BN_4192 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4192 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4188 fxok_BN_4191

@[expose] def ft_BN_4193 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4187 ft_BN_4192

theorem fok_BN_4193 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4193 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4187 fok_BN_4192

theorem fxok_BN_4193 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4193 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4187 fxok_BN_4192

@[expose] def ft_BN_4194 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4194 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4194 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4194 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4194 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4195 : FiniteInitTree4 :=
  (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty)))

theorem fok_BN_4195 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4195 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4195 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4195 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4196 : FiniteInitTree4 :=
  (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15380429, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk) (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafOk)))

theorem fok_BN_4196 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4196 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4196 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4196 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4197 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_4195 ft_BN_4196

theorem fok_BN_4197 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4197 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4195 fok_BN_4196

theorem fxok_BN_4197 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4197 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4195 fxok_BN_4196

@[expose] def ft_BN_4198 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4194 ft_BN_4197

theorem fok_BN_4198 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4198 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4194 fok_BN_4197

theorem fxok_BN_4198 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ } ft_BN_4198 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4194 fxok_BN_4197

@[expose] def ft_BN_4199 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ .leafOk .leafOk)

theorem fok_BN_4199 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4199 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4199 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4199 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4200 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 359, 320⟩ (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 15445647, 32000000⟩ (.split 1 ⟨false, 3379431, 12800000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_4200 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4200 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_4200 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4200 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_4201 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_4199 ft_BN_4200

theorem fok_BN_4201 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4201 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4199 fok_BN_4200

theorem fxok_BN_4201 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4201 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4199 fxok_BN_4200

@[expose] def ft_BN_4202 : FiniteInitTree4 := .split 3 ⟨false, 7706519, 16000000⟩ ft_BN_4198 ft_BN_4201

theorem fok_BN_4202 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4202 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4198 fok_BN_4201

theorem fxok_BN_4202 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4202 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨7706519, 16000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7706519, 16000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4198 fxok_BN_4201

@[expose] def ft_BN_4203 : FiniteInitTree4 := .split 0 ⟨false, 179, 160⟩ ft_BN_4193 ft_BN_4202

theorem fok_BN_4203 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4203 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4193 fok_BN_4202

theorem fxok_BN_4203 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4203 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨179, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨179, 160⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4193 fxok_BN_4202

@[expose] def ft_BN_4204 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_4184 ft_BN_4203

theorem fok_BN_4204 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4204 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4184 fok_BN_4203

theorem fxok_BN_4204 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4204 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4184 fxok_BN_4203

@[expose] def ft_BN_4205 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_4177 ft_BN_4204

theorem fok_BN_4205 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4205 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4177 fok_BN_4204

theorem fxok_BN_4205 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4205 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4177 fxok_BN_4204

@[expose] def ft_BN_4206 : FiniteInitTree4 := .split 3 ⟨false, 767391, 1600000⟩ ft_BN_4176 ft_BN_4205

theorem fok_BN_4206 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4206 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4176 fok_BN_4205

theorem fxok_BN_4206 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4206 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨767391, 1600000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4176 fxok_BN_4205

@[expose] def ft_BN_4207 : FiniteInitTree4 := .split 0 ⟨false, 89, 80⟩ ft_BN_4157 ft_BN_4206

theorem fok_BN_4207 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4207 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_4157 fok_BN_4206

theorem fxok_BN_4207 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_4207 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨11, 10⟩, ru := ⟨89, 80⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ }) (bR := { rl := ⟨89, 80⟩, ru := ⟨9, 8⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨967391, 2000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_4157 fxok_BN_4206

end BerryEsseen.Data.Finite12To14.Floor12

end
