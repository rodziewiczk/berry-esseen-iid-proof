module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 5819. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_5761 : FiniteInitTree4 :=
  (.split 3 ⟨false, 15249993, 32000000⟩ .leafEmpty (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)))) .leafEmpty))

theorem fok_BN_5761 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5761 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5761 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5761 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5762 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_5762 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5762 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5762 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5762 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5763 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_5763 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5763 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5763 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5763 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5764 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5764 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5764 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5764 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5764 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5765 : FiniteInitTree4 := .split 2 ⟨false, 2783, 5120⟩ ft_BN_5763 ft_BN_5764

theorem fok_BN_5765 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5765 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5763 fok_BN_5764

theorem fxok_BN_5765 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5765 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5763 fxok_BN_5764

@[expose] def ft_BN_5766 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5766 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5766 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5766 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5766 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5767 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5765 ft_BN_5766

theorem fok_BN_5767 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5767 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5765 fok_BN_5766

theorem fxok_BN_5767 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5767 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5765 fxok_BN_5766

@[expose] def ft_BN_5768 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5762 ft_BN_5767

theorem fok_BN_5768 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5768 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5762 fok_BN_5767

theorem fxok_BN_5768 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5768 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5762 fxok_BN_5767

@[expose] def ft_BN_5769 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5761 ft_BN_5768

theorem fok_BN_5769 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5769 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5761 fok_BN_5768

theorem fxok_BN_5769 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5769 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5761 fxok_BN_5768

@[expose] def ft_BN_5770 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_5770 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5770 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5770 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5770 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5771 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafEmpty .leafOk)))) (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_5771 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5771 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5771 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5771 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5772 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5770 ft_BN_5771

theorem fok_BN_5772 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5772 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5770 fok_BN_5771

theorem fxok_BN_5772 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5772 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5770 fxok_BN_5771

@[expose] def ft_BN_5773 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_5773 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5773 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5773 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_5773 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5774 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafOk .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk))

theorem fok_BN_5774 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5774 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5774 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5774 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5775 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2829, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_5775 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5775 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5775 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5775 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5776 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5774 ft_BN_5775

theorem fok_BN_5776 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5776 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5774 fok_BN_5775

theorem fxok_BN_5776 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5776 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5774 fxok_BN_5775

@[expose] def ft_BN_5777 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_5773 ft_BN_5776

theorem fok_BN_5777 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5777 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5773 fok_BN_5776

theorem fxok_BN_5777 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5777 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5773 fxok_BN_5776

@[expose] def ft_BN_5778 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5772 ft_BN_5777

theorem fok_BN_5778 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5778 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5772 fok_BN_5777

theorem fxok_BN_5778 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5778 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5772 fxok_BN_5777

@[expose] def ft_BN_5779 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_5769 ft_BN_5778

theorem fok_BN_5779 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5779 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5769 fok_BN_5778

theorem fxok_BN_5779 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5779 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5769 fxok_BN_5778

@[expose] def ft_BN_5780 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5780 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5780 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5780 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5780 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5781 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5779 ft_BN_5780

theorem fok_BN_5781 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5781 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5779 fok_BN_5780

theorem fxok_BN_5781 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_5781 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5779 fxok_BN_5780

@[expose] def ft_BN_5782 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ .leafEmpty (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_5782 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5782 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5782 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5782 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5783 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5783 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5783 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5783 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5783 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5784 : FiniteInitTree4 := .split 2 ⟨false, 2783, 5120⟩ ft_BN_5782 ft_BN_5783

theorem fok_BN_5784 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5784 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5782 fok_BN_5783

theorem fxok_BN_5784 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5784 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5782 fxok_BN_5783

@[expose] def ft_BN_5785 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5785 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5785 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5785 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5785 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5786 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5784 ft_BN_5785

theorem fok_BN_5786 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5786 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5784 fok_BN_5785

theorem fxok_BN_5786 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5786 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5784 fxok_BN_5785

@[expose] def ft_BN_5787 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2783, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)))

theorem fok_BN_5787 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5787 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5787 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5787 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5788 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5788 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5788 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5788 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5788 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5789 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5787 ft_BN_5788

theorem fok_BN_5789 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5789 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5787 fok_BN_5788

theorem fxok_BN_5789 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5789 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5787 fxok_BN_5788

@[expose] def ft_BN_5790 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5786 ft_BN_5789

theorem fok_BN_5790 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5790 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5786 fok_BN_5789

theorem fxok_BN_5790 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5790 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5786 fxok_BN_5789

@[expose] def ft_BN_5791 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafOk .leafOk) .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 34715973, 128000000⟩ (.split 2 ⟨false, 5543, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_5791 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5791 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5791 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5791 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5792 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 5589, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 5589, 10240⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 5589, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_5792 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5792 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5792 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5792 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5793 : FiniteInitTree4 := .split 2 ⟨false, 2783, 5120⟩ ft_BN_5791 ft_BN_5792

theorem fok_BN_5793 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5793 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5791 fok_BN_5792

theorem fxok_BN_5793 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5793 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 2783, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2783, 5120⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5791 fxok_BN_5792

@[expose] def ft_BN_5794 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5794 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5794 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5794 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5794 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5795 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5793 ft_BN_5794

theorem fok_BN_5795 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5795 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5793 fok_BN_5794

theorem fxok_BN_5795 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5795 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5793 fxok_BN_5794

@[expose] def ft_BN_5796 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2783, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty))) .leafEmpty)

theorem fok_BN_5796 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5796 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5796 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5796 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5797 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5795 ft_BN_5796

theorem fok_BN_5797 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5797 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5795 fok_BN_5796

theorem fxok_BN_5797 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5797 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5795 fxok_BN_5796

@[expose] def ft_BN_5798 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5790 ft_BN_5797

theorem fok_BN_5798 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5798 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5790 fok_BN_5797

theorem fxok_BN_5798 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5798 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5790 fxok_BN_5797

@[expose] def ft_BN_5799 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafOk .leafOk)) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafOk .leafOk))))

theorem fok_BN_5799 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5799 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5799 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5799 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5800 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)

theorem fok_BN_5800 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5800 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5800 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5800 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5801 : FiniteInitTree4 := .split 2 ⟨false, 2829, 5120⟩ ft_BN_5799 ft_BN_5800

theorem fok_BN_5801 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5801 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5799 fok_BN_5800

theorem fxok_BN_5801 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5801 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5799 fxok_BN_5800

@[expose] def ft_BN_5802 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2829, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ .leafEmpty (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_5802 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5802 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5802 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5802 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5803 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5801 ft_BN_5802

theorem fok_BN_5803 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5803 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5801 fok_BN_5802

theorem fxok_BN_5803 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5803 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5801 fxok_BN_5802

@[expose] def ft_BN_5804 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafEmpty .leafOk)) .leafOk) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafEmpty .leafOk)) .leafOk)) (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk))

theorem fok_BN_5804 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5804 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5804 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5804 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5805 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2829, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty))

theorem fok_BN_5805 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5805 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5805 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5805 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5806 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5804 ft_BN_5805

theorem fok_BN_5806 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5806 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5804 fok_BN_5805

theorem fxok_BN_5806 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5806 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5804 fxok_BN_5805

@[expose] def ft_BN_5807 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5803 ft_BN_5806

theorem fok_BN_5807 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5807 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5803 fok_BN_5806

theorem fxok_BN_5807 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5807 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5803 fxok_BN_5806

@[expose] def ft_BN_5808 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafOk .leafOk)) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk (.split 2 ⟨false, 1127, 2048⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk))

theorem fok_BN_5808 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5808 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5808 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5808 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5809 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5809 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5809 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5809 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5809 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5810 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 7066083, 25600000⟩ (.split 2 ⟨false, 5681, 10240⟩ .leafEmpty .leafOk) .leafEmpty)))

theorem fok_BN_5810 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5810 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5810 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5810 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5811 : FiniteInitTree4 := .split 2 ⟨false, 2829, 5120⟩ ft_BN_5809 ft_BN_5810

theorem fok_BN_5811 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5811 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5809 fok_BN_5810

theorem fxok_BN_5811 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5811 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 2829, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 2829, 5120⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5809 fxok_BN_5810

@[expose] def ft_BN_5812 : FiniteInitTree4 := .split 1 ⟨false, 17511597, 64000000⟩ ft_BN_5808 ft_BN_5811

theorem fok_BN_5812 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5812 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5808 fok_BN_5811

theorem fxok_BN_5812 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_5812 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 17511597, 64000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 17511597, 64000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5808 fxok_BN_5811

@[expose] def ft_BN_5813 : FiniteInitTree4 :=
  (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 2829, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) .leafOk) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 34715973, 128000000⟩ .leafOk .leafEmpty) .leafOk)) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_5813 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5813 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5813 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5813 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5814 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_5812 ft_BN_5813

theorem fok_BN_5814 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5814 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5812 fok_BN_5813

theorem fxok_BN_5814 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5814 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5812 fxok_BN_5813

@[expose] def ft_BN_5815 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_5807 ft_BN_5814

theorem fok_BN_5815 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5815 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5807 fok_BN_5814

theorem fxok_BN_5815 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5815 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5807 fxok_BN_5814

@[expose] def ft_BN_5816 : FiniteInitTree4 := .split 2 ⟨false, 1403, 2560⟩ ft_BN_5798 ft_BN_5815

theorem fok_BN_5816 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5816 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5798 fok_BN_5815

theorem fxok_BN_5816 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5816 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 1403, 2560⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 1403, 2560⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5798 fxok_BN_5815

@[expose] def ft_BN_5817 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_5817 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5817 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_5817 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5817 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_5818 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_5816 ft_BN_5817

theorem fok_BN_5818 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5818 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5816 fok_BN_5817

theorem fxok_BN_5818 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5818 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5816 fxok_BN_5817

@[expose] def ft_BN_5819 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_5781 ft_BN_5818

theorem fok_BN_5819 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5819 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_5781 fok_BN_5818

theorem fxok_BN_5819 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_5819 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 69, 128⟩, gu := ⟨false, 713, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_5781 fxok_BN_5818

end BerryEsseen.Data.Finite12To14.Floor12

end
