module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 7733. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7655 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1541, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk)))) .leafEmpty)

theorem fok_BN_7655 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7655 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7655 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7655 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7656 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7656 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7656 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7656 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7656 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7657 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7657 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7657 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7657 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7657 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7658 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_7656 ft_BN_7657

theorem fok_BN_7658 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7658 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7656 fok_BN_7657

theorem fxok_BN_7658 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7658 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7656 fxok_BN_7657

@[expose] def ft_BN_7659 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_7659 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7659 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7659 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7659 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7660 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_7658 ft_BN_7659

theorem fok_BN_7660 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7660 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7658 fok_BN_7659

theorem fxok_BN_7660 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7660 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7658 fxok_BN_7659

@[expose] def ft_BN_7661 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7655 ft_BN_7660

theorem fok_BN_7661 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7661 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7655 fok_BN_7660

theorem fxok_BN_7661 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7661 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7655 fxok_BN_7660

@[expose] def ft_BN_7662 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1541, 2560⟩ (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk)) .leafOk)) .leafEmpty)

theorem fok_BN_7662 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7662 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7662 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7662 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7663 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7663 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7663 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7663 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7663 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7664 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7664 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7664 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7664 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7664 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7665 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_7663 ft_BN_7664

theorem fok_BN_7665 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7665 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7663 fok_BN_7664

theorem fxok_BN_7665 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7665 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7663 fxok_BN_7664

@[expose] def ft_BN_7666 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7666 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7666 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7666 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7666 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7667 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_7665 ft_BN_7666

theorem fok_BN_7667 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7667 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7665 fok_BN_7666

theorem fxok_BN_7667 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7667 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7665 fxok_BN_7666

@[expose] def ft_BN_7668 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7662 ft_BN_7667

theorem fok_BN_7668 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7668 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7662 fok_BN_7667

theorem fxok_BN_7668 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7668 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7662 fxok_BN_7667

@[expose] def ft_BN_7669 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_7661 ft_BN_7668

theorem fok_BN_7669 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7669 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7661 fok_BN_7668

theorem fxok_BN_7669 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7669 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7661 fxok_BN_7668

@[expose] def ft_BN_7670 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk)) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk)))

theorem fok_BN_7670 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7670 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7670 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7670 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7671 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk)) .leafOk)) .leafEmpty)

theorem fok_BN_7671 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7671 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7671 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7671 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7672 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)))

theorem fok_BN_7672 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7672 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7672 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7672 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7673 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30467377, 64000000⟩ .leafOk (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 6141, 10240⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7673 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7673 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7673 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7673 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7674 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_7672 ft_BN_7673

theorem fok_BN_7674 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7674 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7672 fok_BN_7673

theorem fxok_BN_7674 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7674 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7672 fxok_BN_7673

@[expose] def ft_BN_7675 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_7671 ft_BN_7674

theorem fok_BN_7675 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7675 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7671 fok_BN_7674

theorem fxok_BN_7675 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7675 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7671 fxok_BN_7674

@[expose] def ft_BN_7676 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_7676 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7676 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7676 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7676 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7677 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk))))

theorem fok_BN_7677 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7677 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7677 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7677 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7678 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 7066083, 25600000⟩ .leafOk (.split 2 ⟨false, 6141, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk) .leafOk))))

theorem fok_BN_7678 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7678 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7678 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7678 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7679 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_7677 ft_BN_7678

theorem fok_BN_7679 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7679 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7677 fok_BN_7678

theorem fxok_BN_7679 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7679 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7677 fxok_BN_7678

@[expose] def ft_BN_7680 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_7676 ft_BN_7679

theorem fok_BN_7680 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7680 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7676 fok_BN_7679

theorem fxok_BN_7680 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7680 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7676 fxok_BN_7679

@[expose] def ft_BN_7681 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7675 ft_BN_7680

theorem fok_BN_7681 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7681 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7675 fok_BN_7680

theorem fxok_BN_7681 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7681 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7675 fxok_BN_7680

@[expose] def ft_BN_7682 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7670 ft_BN_7681

theorem fok_BN_7682 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7682 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7670 fok_BN_7681

theorem fxok_BN_7682 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7682 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7670 fxok_BN_7681

@[expose] def ft_BN_7683 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7683 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7683 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7683 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7683 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7684 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_7684 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7684 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7684 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7684 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7685 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ .leafEmpty (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafOk) .leafOk) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk)) .leafOk)) .leafEmpty))

theorem fok_BN_7685 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7685 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7685 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7685 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7686 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7684 ft_BN_7685

theorem fok_BN_7686 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7686 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7684 fok_BN_7685

theorem fxok_BN_7686 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7686 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7684 fxok_BN_7685

@[expose] def ft_BN_7687 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7683 ft_BN_7686

theorem fok_BN_7687 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7687 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7683 fok_BN_7686

theorem fxok_BN_7687 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7687 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7683 fxok_BN_7686

@[expose] def ft_BN_7688 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_7682 ft_BN_7687

theorem fok_BN_7688 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7688 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7682 fok_BN_7687

theorem fxok_BN_7688 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7688 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7682 fxok_BN_7687

@[expose] def ft_BN_7689 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7689 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7689 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7689 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7689 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7690 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk))

theorem fok_BN_7690 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7690 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7690 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7690 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7691 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6106519, 12800000⟩ .leafOk (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)))) (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk))

theorem fok_BN_7691 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7691 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7691 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7691 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7692 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7690 ft_BN_7691

theorem fok_BN_7692 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7692 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7690 fok_BN_7691

theorem fxok_BN_7692 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7692 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7690 fxok_BN_7691

@[expose] def ft_BN_7693 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7689 ft_BN_7692

theorem fok_BN_7693 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7693 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7689 fok_BN_7692

theorem fxok_BN_7693 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7693 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7689 fxok_BN_7692

@[expose] def ft_BN_7694 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_7694 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7694 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7694 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7694 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7695 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30467377, 64000000⟩ .leafOk (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)))) .leafOk)

theorem fok_BN_7695 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7695 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7695 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7695 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7696 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6187, 10240⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7696 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7696 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7696 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7696 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7697 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 6106519, 12800000⟩ .leafOk (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk .leafEmpty) .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 61097799, 128000000⟩ .leafOk .leafOk)) .leafEmpty) .leafOk)))

theorem fok_BN_7697 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7697 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7697 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7697 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7698 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7696 ft_BN_7697

theorem fok_BN_7698 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7698 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7696 fok_BN_7697

theorem fxok_BN_7698 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7698 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7696 fxok_BN_7697

@[expose] def ft_BN_7699 : FiniteInitTree4 :=
  (.split 2 ⟨false, 621, 1024⟩ .leafOk .leafOk)

theorem fok_BN_7699 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7699 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7699 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7699 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7700 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7698 ft_BN_7699

theorem fok_BN_7700 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7700 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7698 fok_BN_7699

theorem fxok_BN_7700 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7700 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7698 fxok_BN_7699

@[expose] def ft_BN_7701 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7695 ft_BN_7700

theorem fok_BN_7701 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7701 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7695 fok_BN_7700

theorem fxok_BN_7701 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7701 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7695 fxok_BN_7700

@[expose] def ft_BN_7702 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7694 ft_BN_7701

theorem fok_BN_7702 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7702 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7694 fok_BN_7701

theorem fxok_BN_7702 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7702 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7694 fxok_BN_7701

@[expose] def ft_BN_7703 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_7693 ft_BN_7702

theorem fok_BN_7703 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7703 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7693 fok_BN_7702

theorem fxok_BN_7703 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7703 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7693 fxok_BN_7702

@[expose] def ft_BN_7704 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7688 ft_BN_7703

theorem fok_BN_7704 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7704 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7688 fok_BN_7703

theorem fxok_BN_7704 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7704 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7688 fxok_BN_7703

@[expose] def ft_BN_7705 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1541, 2560⟩ (.split 0 ⟨false, 367, 320⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk)) .leafOk) .leafOk) .leafOk)

theorem fok_BN_7705 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7705 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7705 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7705 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7706 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk)) (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3059, 5120⟩ .leafOk (.split 0 ⟨false, 733, 640⟩ .leafOk (.split 3 ⟨false, 30663031, 64000000⟩ .leafOk .leafOk))) (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 733, 640⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7706 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7706 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7706 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7706 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7707 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 1219, 2048⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7707 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7707 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7707 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7707 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7708 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ .leafOk (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ (.split 2 ⟨false, 6141, 10240⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7708 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7708 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7708 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7708 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7709 : FiniteInitTree4 := .split 2 ⟨false, 3059, 5120⟩ ft_BN_7707 ft_BN_7708

theorem fok_BN_7709 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7709 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7707 fok_BN_7708

theorem fxok_BN_7709 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7709 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 3059, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 3059, 5120⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7707 fxok_BN_7708

@[expose] def ft_BN_7710 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3059, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7710 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7710 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7710 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7710 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7711 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7709 ft_BN_7710

theorem fok_BN_7711 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7711 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7709 fok_BN_7710

theorem fxok_BN_7711 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7711 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7709 fxok_BN_7710

@[expose] def ft_BN_7712 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3059, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) .leafOk) .leafOk))

theorem fok_BN_7712 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7712 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7712 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7712 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7713 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3059, 5120⟩ .leafEmpty (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty)))

theorem fok_BN_7713 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7713 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7713 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7713 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7714 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7712 ft_BN_7713

theorem fok_BN_7714 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7714 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7712 fok_BN_7713

theorem fxok_BN_7714 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7714 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7712 fxok_BN_7713

@[expose] def ft_BN_7715 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_7711 ft_BN_7714

theorem fok_BN_7715 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7715 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7711 fok_BN_7714

theorem fxok_BN_7715 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7715 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7711 fxok_BN_7714

@[expose] def ft_BN_7716 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7706 ft_BN_7715

theorem fok_BN_7716 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7716 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7706 fok_BN_7715

theorem fxok_BN_7716 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7716 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7706 fxok_BN_7715

@[expose] def ft_BN_7717 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 621, 1024⟩ .leafOk .leafOk) .leafOk) (.split 1 ⟨false, 18126039, 64000000⟩ .leafOk (.split 2 ⟨false, 621, 1024⟩ .leafOk .leafOk)))

theorem fok_BN_7717 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7717 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7717 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7717 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7718 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 6187, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 12245647, 25600000⟩ .leafOk .leafOk))))))

theorem fok_BN_7718 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7718 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7718 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7718 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7719 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 6233, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 61163017, 128000000⟩ .leafOk .leafOk)))) .leafOk))

theorem fok_BN_7719 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7719 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7719 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7719 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7720 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7718 ft_BN_7719

theorem fok_BN_7720 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7720 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7718 fok_BN_7719

theorem fxok_BN_7720 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7720 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7718 fxok_BN_7719

@[expose] def ft_BN_7721 : FiniteInitTree4 :=
  (.split 2 ⟨false, 621, 1024⟩ (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30597813, 64000000⟩ .leafOk (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk))))

theorem fok_BN_7721 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7721 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7721 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7721 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7722 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7720 ft_BN_7721

theorem fok_BN_7722 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7722 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7720 fok_BN_7721

theorem fxok_BN_7722 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7722 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7720 fxok_BN_7721

@[expose] def ft_BN_7723 : FiniteInitTree4 :=
  .leafOk

theorem fok_BN_7723 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7723 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7723 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7723 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7724 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30663031, 64000000⟩ .leafOk .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty))

theorem fok_BN_7724 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7724 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7724 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7724 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7725 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 6233, 10240⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)) .leafEmpty) .leafEmpty))

theorem fok_BN_7725 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7725 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7725 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7725 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7726 : FiniteInitTree4 := .split 2 ⟨false, 621, 1024⟩ ft_BN_7724 ft_BN_7725

theorem fok_BN_7726 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7726 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7724 fok_BN_7725

theorem fxok_BN_7726 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7726 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 621, 1024⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 621, 1024⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7724 fxok_BN_7725

@[expose] def ft_BN_7727 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7723 ft_BN_7726

theorem fok_BN_7727 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7727 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7723 fok_BN_7726

theorem fxok_BN_7727 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7727 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7723 fxok_BN_7726

@[expose] def ft_BN_7728 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_7722 ft_BN_7727

theorem fok_BN_7728 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7728 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7722 fok_BN_7727

theorem fxok_BN_7728 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7728 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7722 fxok_BN_7727

@[expose] def ft_BN_7729 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7717 ft_BN_7728

theorem fok_BN_7729 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7729 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7717 fok_BN_7728

theorem fxok_BN_7729 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7729 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7717 fxok_BN_7728

@[expose] def ft_BN_7730 : FiniteInitTree4 := .split 2 ⟨false, 1541, 2560⟩ ft_BN_7716 ft_BN_7729

theorem fok_BN_7730 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7730 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7716 fok_BN_7729

theorem fxok_BN_7730 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7730 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 1541, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 1541, 2560⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7716 fxok_BN_7729

@[expose] def ft_BN_7731 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7705 ft_BN_7730

theorem fok_BN_7731 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7731 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7705 fok_BN_7730

theorem fxok_BN_7731 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7731 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7705 fxok_BN_7730

@[expose] def ft_BN_7732 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_7704 ft_BN_7731

theorem fok_BN_7732 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7732 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7704 fok_BN_7731

theorem fxok_BN_7732 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7732 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7704 fxok_BN_7731

@[expose] def ft_BN_7733 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_7669 ft_BN_7732

theorem fok_BN_7733 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7733 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7669 fok_BN_7732

theorem fxok_BN_7733 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7733 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 759, 1280⟩, gu := ⟨false, 391, 640⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7669 fxok_BN_7732

end BerryEsseen.Data.Finite12To14.Floor12

end
