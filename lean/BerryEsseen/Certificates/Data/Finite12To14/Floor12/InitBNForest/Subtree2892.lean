module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 2892. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_2790 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2790 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2790 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2790 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2790 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2791 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2791 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2791 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2791 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2791 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2792 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_2790 ft_BN_2791

theorem fok_BN_2792 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2792 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2790 fok_BN_2791

theorem fxok_BN_2792 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2792 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2790 fxok_BN_2791

@[expose] def ft_BN_2793 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2793 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2793 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2793 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2793 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2794 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2794 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2794 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2794 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2794 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2795 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_2793 ft_BN_2794

theorem fok_BN_2795 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2795 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2793 fok_BN_2794

theorem fxok_BN_2795 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2795 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2793 fxok_BN_2794

@[expose] def ft_BN_2796 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2792 ft_BN_2795

theorem fok_BN_2796 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2796 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2792 fok_BN_2795

theorem fxok_BN_2796 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2796 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2792 fxok_BN_2795

@[expose] def ft_BN_2797 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2797 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2797 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2797 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2797 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2798 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1311, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk))))

theorem fok_BN_2798 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2798 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2798 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2798 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2799 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2797 ft_BN_2798

theorem fok_BN_2799 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2799 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2797 fok_BN_2798

theorem fxok_BN_2799 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2799 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2797 fxok_BN_2798

@[expose] def ft_BN_2800 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2796 ft_BN_2799

theorem fok_BN_2800 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2800 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2796 fok_BN_2799

theorem fxok_BN_2800 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2800 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2796 fxok_BN_2799

@[expose] def ft_BN_2801 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_2801 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2801 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2801 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2801 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2802 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk) (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_2802 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2802 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2802 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2802 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2803 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2801 ft_BN_2802

theorem fok_BN_2803 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2803 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2801 fok_BN_2802

theorem fxok_BN_2803 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2803 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2801 fxok_BN_2802

@[expose] def ft_BN_2804 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk)))

theorem fok_BN_2804 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2804 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2804 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2804 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2805 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29684761, 64000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk)))

theorem fok_BN_2805 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2805 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2805 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2805 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2806 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2804 ft_BN_2805

theorem fok_BN_2806 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2806 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2804 fok_BN_2805

theorem fxok_BN_2806 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2806 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2804 fxok_BN_2805

@[expose] def ft_BN_2807 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_2803 ft_BN_2806

theorem fok_BN_2807 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2807 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2803 fok_BN_2806

theorem fxok_BN_2807 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2807 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2803 fxok_BN_2806

@[expose] def ft_BN_2808 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2808 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2808 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2808 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2808 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2809 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2809 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2809 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2809 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2809 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2810 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_2808 ft_BN_2809

theorem fok_BN_2810 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2810 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2808 fok_BN_2809

theorem fxok_BN_2810 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2810 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2808 fxok_BN_2809

@[expose] def ft_BN_2811 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2807 ft_BN_2810

theorem fok_BN_2811 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2811 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2807 fok_BN_2810

theorem fxok_BN_2811 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2811 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2807 fxok_BN_2810

@[expose] def ft_BN_2812 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2599, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29815197, 64000000⟩ .leafOk .leafOk)))) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2812 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2812 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2812 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2812 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2813 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2813 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2813 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2813 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2813 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2814 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_2812 ft_BN_2813

theorem fok_BN_2814 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2814 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2812 fok_BN_2813

theorem fxok_BN_2814 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2814 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2812 fxok_BN_2813

@[expose] def ft_BN_2815 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2599, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_2815 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2815 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2815 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2815 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2816 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_2816 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2816 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2816 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2816 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2817 : FiniteInitTree4 :=
  (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk) (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk))

theorem fok_BN_2817 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ } ft_BN_2817 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2817 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ } ft_BN_2817 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2818 : FiniteInitTree4 :=
  (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 529, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 5976083, 12800000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 5976083, 12800000⟩ (.split 1 ⟨false, 31029321, 128000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 529, 1024⟩ .leafOk .leafOk))

theorem fok_BN_2818 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2818 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2818 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2818 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2819 : FiniteInitTree4 := .split 3 ⟨false, 14923903, 32000000⟩ ft_BN_2817 ft_BN_2818

theorem fok_BN_2819 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2819 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2817 fok_BN_2818

theorem fxok_BN_2819 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2819 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2817 fxok_BN_2818

@[expose] def ft_BN_2820 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2816 ft_BN_2819

theorem fok_BN_2820 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2820 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2816 fok_BN_2819

theorem fxok_BN_2820 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2820 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2816 fxok_BN_2819

@[expose] def ft_BN_2821 : FiniteInitTree4 := .split 2 ⟨false, 1311, 2560⟩ ft_BN_2815 ft_BN_2820

theorem fok_BN_2821 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2821 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2815 fok_BN_2820

theorem fxok_BN_2821 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2821 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 1311, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1311, 2560⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2815 fxok_BN_2820

@[expose] def ft_BN_2822 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2814 ft_BN_2821

theorem fok_BN_2822 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2822 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2814 fok_BN_2821

theorem fxok_BN_2822 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2822 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2814 fxok_BN_2821

@[expose] def ft_BN_2823 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2811 ft_BN_2822

theorem fok_BN_2823 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2823 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2811 fok_BN_2822

theorem fxok_BN_2823 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2823 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2811 fxok_BN_2822

@[expose] def ft_BN_2824 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2800 ft_BN_2823

theorem fok_BN_2824 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2824 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2800 fok_BN_2823

theorem fxok_BN_2824 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2824 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2800 fxok_BN_2823

@[expose] def ft_BN_2825 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_2825 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2825 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2825 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2825 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2826 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2826 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2826 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2826 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2826 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2827 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2737, 5120⟩ .leafOk (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk))) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2827 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2827 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2827 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2827 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2828 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2826 ft_BN_2827

theorem fok_BN_2828 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2828 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2826 fok_BN_2827

theorem fxok_BN_2828 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2828 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2826 fxok_BN_2827

@[expose] def ft_BN_2829 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2825 ft_BN_2828

theorem fok_BN_2829 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2829 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2825 fok_BN_2828

theorem fxok_BN_2829 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2829 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2825 fxok_BN_2828

@[expose] def ft_BN_2830 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1357, 2560⟩ (.split 0 ⟨false, 73, 64⟩ .leafOk (.split 3 ⟨false, 14923903, 32000000⟩ .leafOk (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_2830 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2830 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2830 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2830 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2831 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2831 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2831 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2831 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2831 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2832 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_2832 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2832 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2832 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2832 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2833 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2831 ft_BN_2832

theorem fok_BN_2833 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2833 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2831 fok_BN_2832

theorem fxok_BN_2833 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2833 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2831 fxok_BN_2832

@[expose] def ft_BN_2834 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2830 ft_BN_2833

theorem fok_BN_2834 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2834 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2830 fok_BN_2833

theorem fxok_BN_2834 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2834 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2830 fxok_BN_2833

@[expose] def ft_BN_2835 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2829 ft_BN_2834

theorem fok_BN_2835 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2835 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2829 fok_BN_2834

theorem fxok_BN_2835 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2835 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2829 fxok_BN_2834

@[expose] def ft_BN_2836 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafEmpty)) (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_2836 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2836 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2836 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2836 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2837 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29749979, 64000000⟩ .leafOk .leafOk)) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29749979, 64000000⟩ (.split 1 ⟨false, 30414879, 128000000⟩ .leafEmpty .leafOk) .leafOk)))))

theorem fok_BN_2837 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2837 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2837 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2837 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2838 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2836 ft_BN_2837

theorem fok_BN_2838 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2838 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2836 fok_BN_2837

theorem fxok_BN_2838 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2838 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2836 fxok_BN_2837

@[expose] def ft_BN_2839 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2839 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2839 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2839 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2839 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2840 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2838 ft_BN_2839

theorem fok_BN_2840 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2840 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2838 fok_BN_2839

theorem fxok_BN_2840 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2840 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2838 fxok_BN_2839

@[expose] def ft_BN_2841 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk (.split 3 ⟨false, 29684761, 64000000⟩ (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk))) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk .leafOk))

theorem fok_BN_2841 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2841 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2841 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2841 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2842 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2691, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 29684761, 64000000⟩ (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 29684761, 64000000⟩ (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk) .leafOk)))) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_2842 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2842 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2842 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2842 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2843 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2841 ft_BN_2842

theorem fok_BN_2843 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2843 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2841 fok_BN_2842

theorem fxok_BN_2843 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2843 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2841 fxok_BN_2842

@[expose] def ft_BN_2844 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafEmpty) .leafOk))

theorem fok_BN_2844 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2844 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2844 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2844 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2845 : FiniteInitTree4 :=
  (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2737, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29684761, 64000000⟩ (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk)))

theorem fok_BN_2845 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨2971737, 6400000⟩ } ft_BN_2845 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2845 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨2971737, 6400000⟩ } ft_BN_2845 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2846 : FiniteInitTree4 :=
  (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29749979, 64000000⟩ .leafOk (.split 1 ⟨false, 31029321, 128000000⟩ .leafEmpty .leafOk)))) (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk))

theorem fok_BN_2846 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨2971737, 6400000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2846 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2846 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨2971737, 6400000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2846 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2847 : FiniteInitTree4 := .split 3 ⟨false, 2971737, 6400000⟩ ft_BN_2845 ft_BN_2846

theorem fok_BN_2847 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2847 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨2971737, 6400000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨2971737, 6400000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2845 fok_BN_2846

theorem fxok_BN_2847 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2847 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨2971737, 6400000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨2971737, 6400000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2845 fxok_BN_2846

@[expose] def ft_BN_2848 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2844 ft_BN_2847

theorem fok_BN_2848 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2848 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2844 fok_BN_2847

theorem fxok_BN_2848 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2848 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2844 fxok_BN_2847

@[expose] def ft_BN_2849 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2843 ft_BN_2848

theorem fok_BN_2849 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2849 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2843 fok_BN_2848

theorem fxok_BN_2849 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2849 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2843 fxok_BN_2848

@[expose] def ft_BN_2850 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2840 ft_BN_2849

theorem fok_BN_2850 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2850 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2840 fok_BN_2849

theorem fxok_BN_2850 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2850 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2840 fxok_BN_2849

@[expose] def ft_BN_2851 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafEmpty) .leafOk)))

theorem fok_BN_2851 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2851 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2851 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2851 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2852 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 15053829, 64000000⟩ .leafEmpty (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafEmpty))))

theorem fok_BN_2852 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2852 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2852 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2852 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2853 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2851 ft_BN_2852

theorem fok_BN_2853 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2853 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2851 fok_BN_2852

theorem fxok_BN_2853 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2853 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2851 fxok_BN_2852

@[expose] def ft_BN_2854 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_2854 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2854 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2854 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2854 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2855 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafOk (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29815197, 64000000⟩ .leafOk (.split 1 ⟨false, 31029321, 128000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2691, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_2855 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2855 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2855 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2855 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2856 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2854 ft_BN_2855

theorem fok_BN_2856 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2856 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2854 fok_BN_2855

theorem fxok_BN_2856 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2856 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2854 fxok_BN_2855

@[expose] def ft_BN_2857 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_2857 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2857 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2857 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2857 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2858 : FiniteInitTree4 :=
  (.split 1 ⟨false, 15668271, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29815197, 64000000⟩ (.split 1 ⟨false, 31029321, 128000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk)) (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk))

theorem fok_BN_2858 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ } ft_BN_2858 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2858 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ } ft_BN_2858 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2859 : FiniteInitTree4 :=
  (.split 1 ⟨false, 15668271, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 5976083, 12800000⟩ .leafOk (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 5976083, 12800000⟩ (.split 1 ⟨false, 31643763, 128000000⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_2859 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2859 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2859 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2859 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2860 : FiniteInitTree4 := .split 3 ⟨false, 14923903, 32000000⟩ ft_BN_2858 ft_BN_2859

theorem fok_BN_2860 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2860 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2858 fok_BN_2859

theorem fxok_BN_2860 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2860 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨14923903, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨14923903, 32000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2858 fxok_BN_2859

@[expose] def ft_BN_2861 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2857 ft_BN_2860

theorem fok_BN_2861 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2861 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2857 fok_BN_2860

theorem fxok_BN_2861 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2861 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2857 fxok_BN_2860

@[expose] def ft_BN_2862 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2856 ft_BN_2861

theorem fok_BN_2862 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2862 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2856 fok_BN_2861

theorem fxok_BN_2862 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2862 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2856 fxok_BN_2861

@[expose] def ft_BN_2863 : FiniteInitTree4 := .split 1 ⟨false, 307221, 1280000⟩ ft_BN_2853 ft_BN_2862

theorem fok_BN_2863 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2863 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2853 fok_BN_2862

theorem fxok_BN_2863 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2863 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 307221, 1280000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 1280000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2853 fxok_BN_2862

@[expose] def ft_BN_2864 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2850 ft_BN_2863

theorem fok_BN_2864 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2864 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2850 fok_BN_2863

theorem fxok_BN_2864 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2864 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2850 fxok_BN_2863

@[expose] def ft_BN_2865 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2835 ft_BN_2864

theorem fok_BN_2865 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2865 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2835 fok_BN_2864

theorem fxok_BN_2865 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2865 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2835 fxok_BN_2864

@[expose] def ft_BN_2866 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_2824 ft_BN_2865

theorem fok_BN_2866 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2866 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2824 fok_BN_2865

theorem fxok_BN_2866 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2866 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2824 fxok_BN_2865

@[expose] def ft_BN_2867 : FiniteInitTree4 :=
  (.split 0 ⟨false, 183, 160⟩ .leafEmpty (.split 3 ⟨false, 7445647, 16000000⟩ .leafEmpty (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1311, 2560⟩ .leafEmpty (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 14923903, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)))

theorem fok_BN_2867 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2867 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2867 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2867 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2868 : FiniteInitTree4 :=
  (.split 1 ⟨false, 8294967, 32000000⟩ (.split 2 ⟨false, 1357, 2560⟩ .leafEmpty (.split 0 ⟨false, 73, 64⟩ .leafEmpty (.split 3 ⟨false, 2971737, 6400000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_2868 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2868 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2868 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2868 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2869 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 14923903, 32000000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2869 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2869 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2869 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2869 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2870 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2870 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2870 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2870 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2870 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2871 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2869 ft_BN_2870

theorem fok_BN_2871 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2871 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2869 fok_BN_2870

theorem fxok_BN_2871 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2871 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2869 fxok_BN_2870

@[expose] def ft_BN_2872 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2872 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2872 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2872 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2872 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2873 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_2871 ft_BN_2872

theorem fok_BN_2873 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2873 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2871 fok_BN_2872

theorem fxok_BN_2873 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2873 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2871 fxok_BN_2872

@[expose] def ft_BN_2874 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2868 ft_BN_2873

theorem fok_BN_2874 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2874 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2868 fok_BN_2873

theorem fxok_BN_2874 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2874 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2868 fxok_BN_2873

@[expose] def ft_BN_2875 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 2971737, 6400000⟩ .leafEmpty (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2691, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 29749979, 64000000⟩ (.split 1 ⟨false, 6451641, 25600000⟩ .leafOk .leafEmpty) .leafOk))) .leafEmpty)))

theorem fok_BN_2875 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2875 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2875 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2875 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2876 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_2876 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2876 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2876 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2876 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2877 : FiniteInitTree4 :=
  (.split 3 ⟨false, 2971737, 6400000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_2877 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2877 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2877 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2877 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2878 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2876 ft_BN_2877

theorem fok_BN_2878 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2878 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2876 fok_BN_2877

theorem fxok_BN_2878 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2878 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2876 fxok_BN_2877

@[expose] def ft_BN_2879 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2875 ft_BN_2878

theorem fok_BN_2879 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2879 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2875 fok_BN_2878

theorem fxok_BN_2879 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2879 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2875 fxok_BN_2878

@[expose] def ft_BN_2880 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2880 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2880 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2880 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2880 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2881 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_2879 ft_BN_2880

theorem fok_BN_2881 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2881 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2879 fok_BN_2880

theorem fxok_BN_2881 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ } ft_BN_2881 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2879 fxok_BN_2880

@[expose] def ft_BN_2882 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_2882 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2882 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2882 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2882 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2883 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 16282713, 64000000⟩ .leafOk (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk)))

theorem fok_BN_2883 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2883 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2883 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2883 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2884 : FiniteInitTree4 :=
  (.split 3 ⟨false, 14923903, 32000000⟩ (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk) (.split 0 ⟨false, 147, 128⟩ .leafOk .leafOk)) (.split 2 ⟨false, 2737, 5120⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 16282713, 64000000⟩ (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 2737, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_2884 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2884 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2884 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2884 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2885 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_2883 ft_BN_2884

theorem fok_BN_2885 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2885 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2883 fok_BN_2884

theorem fxok_BN_2885 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2885 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2883 fxok_BN_2884

@[expose] def ft_BN_2886 : FiniteInitTree4 := .split 2 ⟨false, 1357, 2560⟩ ft_BN_2882 ft_BN_2885

theorem fok_BN_2886 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2886 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2882 fok_BN_2885

theorem fxok_BN_2886 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2886 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 1357, 2560⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 1357, 2560⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2882 fxok_BN_2885

@[expose] def ft_BN_2887 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_2887 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2887 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_2887 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2887 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_2888 : FiniteInitTree4 := .split 1 ⟨false, 8294967, 32000000⟩ ft_BN_2886 ft_BN_2887

theorem fok_BN_2888 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2888 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2886 fok_BN_2887

theorem fxok_BN_2888 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2888 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 8294967, 32000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8294967, 32000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2886 fxok_BN_2887

@[expose] def ft_BN_2889 : FiniteInitTree4 := .split 3 ⟨false, 7445647, 16000000⟩ ft_BN_2881 ft_BN_2888

theorem fok_BN_2889 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2889 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2881 fok_BN_2888

theorem fxok_BN_2889 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2889 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨7445647, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨7445647, 16000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2881 fxok_BN_2888

@[expose] def ft_BN_2890 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_2874 ft_BN_2889

theorem fok_BN_2890 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2890 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2874 fok_BN_2889

theorem fxok_BN_2890 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2890 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2874 fxok_BN_2889

@[expose] def ft_BN_2891 : FiniteInitTree4 := .split 2 ⟨false, 667, 1280⟩ ft_BN_2867 ft_BN_2890

theorem fok_BN_2891 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2891 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2867 fok_BN_2890

theorem fxok_BN_2891 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2891 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 667, 1280⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 667, 1280⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2867 fxok_BN_2890

@[expose] def ft_BN_2892 : FiniteInitTree4 := .split 1 ⟨false, 3993873, 16000000⟩ ft_BN_2866 ft_BN_2891

theorem fok_BN_2892 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2892 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_2866 fok_BN_2891

theorem fxok_BN_2892 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ } ft_BN_2892 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 4000000⟩, bu := ⟨false, 3993873, 16000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 3993873, 16000000⟩, bu := ⟨false, 2150547, 8000000⟩, gl := ⟨false, 161, 320⟩, gu := ⟨false, 69, 128⟩, ml := ⟨3706519, 8000000⟩, mu := ⟨467391, 1000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_2866 fxok_BN_2891

end BerryEsseen.Data.Finite12To14.Floor12

end
