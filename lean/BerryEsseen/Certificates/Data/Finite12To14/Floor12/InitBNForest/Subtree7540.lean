module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 7540. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7464 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_7464 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7464 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7464 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7464 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7465 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15249993, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk) .leafOk)))

theorem fok_BN_7465 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7465 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7465 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7465 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7466 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_7464 ft_BN_7465

theorem fok_BN_7466 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7466 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7464 fok_BN_7465

theorem fxok_BN_7466 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7466 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7464 fxok_BN_7465

@[expose] def ft_BN_7467 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_7467 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7467 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7467 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7467 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7468 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_7468 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7468 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7468 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7468 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7469 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)

theorem fok_BN_7469 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7469 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7469 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7469 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7470 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_7468 ft_BN_7469

theorem fok_BN_7470 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7470 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7468 fok_BN_7469

theorem fxok_BN_7470 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7470 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7468 fxok_BN_7469

@[expose] def ft_BN_7471 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 6106519, 12800000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_7471 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7471 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7471 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7471 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7472 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7470 ft_BN_7471

theorem fok_BN_7472 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7472 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7470 fok_BN_7471

theorem fxok_BN_7472 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7472 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7470 fxok_BN_7471

@[expose] def ft_BN_7473 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7467 ft_BN_7472

theorem fok_BN_7473 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7473 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7467 fok_BN_7472

theorem fxok_BN_7473 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7473 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7467 fxok_BN_7472

@[expose] def ft_BN_7474 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk))

theorem fok_BN_7474 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7474 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7474 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7474 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7475 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty))))

theorem fok_BN_7475 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7475 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7475 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7475 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7476 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7474 ft_BN_7475

theorem fok_BN_7476 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7476 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7474 fok_BN_7475

theorem fxok_BN_7476 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7476 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7474 fxok_BN_7475

@[expose] def ft_BN_7477 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk))

theorem fok_BN_7477 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7477 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7477 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7477 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7478 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7478 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7478 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7478 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7478 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7479 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafOk .leafOk) .leafEmpty)))

theorem fok_BN_7479 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7479 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7479 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7479 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7480 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_7478 ft_BN_7479

theorem fok_BN_7480 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7480 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7478 fok_BN_7479

theorem fxok_BN_7480 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7480 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7478 fxok_BN_7479

@[expose] def ft_BN_7481 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7477 ft_BN_7480

theorem fok_BN_7481 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7481 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7477 fok_BN_7480

theorem fxok_BN_7481 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7481 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7477 fxok_BN_7480

@[expose] def ft_BN_7482 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7476 ft_BN_7481

theorem fok_BN_7482 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7482 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7476 fok_BN_7481

theorem fxok_BN_7482 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7482 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7476 fxok_BN_7481

@[expose] def ft_BN_7483 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_7473 ft_BN_7482

theorem fok_BN_7483 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7483 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7473 fok_BN_7482

theorem fxok_BN_7483 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7483 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7473 fxok_BN_7482

@[expose] def ft_BN_7484 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7484 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7484 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7484 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7484 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7485 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ (.split 0 ⟨false, 729, 640⟩ .leafEmpty (.split 3 ⟨false, 30467377, 64000000⟩ .leafEmpty (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty))))

theorem fok_BN_7485 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7485 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7485 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7485 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7486 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7484 ft_BN_7485

theorem fok_BN_7486 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7486 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7484 fok_BN_7485

theorem fxok_BN_7486 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7486 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7484 fxok_BN_7485

@[expose] def ft_BN_7487 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7487 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7487 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7487 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7487 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7488 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7488 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7488 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7488 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7488 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7489 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafEmpty .leafOk)) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_7489 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7489 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7489 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7489 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7490 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_7488 ft_BN_7489

theorem fok_BN_7490 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7490 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7488 fok_BN_7489

theorem fxok_BN_7490 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7490 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7488 fxok_BN_7489

@[expose] def ft_BN_7491 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7487 ft_BN_7490

theorem fok_BN_7491 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7491 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7487 fok_BN_7490

theorem fxok_BN_7491 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7491 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7487 fxok_BN_7490

@[expose] def ft_BN_7492 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7486 ft_BN_7491

theorem fok_BN_7492 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7492 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7486 fok_BN_7491

theorem fxok_BN_7492 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7492 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7486 fxok_BN_7491

@[expose] def ft_BN_7493 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7493 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7493 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7493 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7493 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7494 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7494 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7494 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7494 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7494 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7495 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 30467377, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7495 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7495 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7495 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7495 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7496 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_7494 ft_BN_7495

theorem fok_BN_7496 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7496 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7494 fok_BN_7495

theorem fxok_BN_7496 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7496 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7494 fxok_BN_7495

@[expose] def ft_BN_7497 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7493 ft_BN_7496

theorem fok_BN_7497 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7497 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7493 fok_BN_7496

theorem fxok_BN_7497 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ } ft_BN_7497 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7493 fxok_BN_7496

@[expose] def ft_BN_7498 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7498 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7498 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7498 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7498 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7499 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_7499 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7499 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7499 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7499 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7500 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 6106519, 12800000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafOk)))

theorem fok_BN_7500 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7500 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7500 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7500 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7501 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_7499 ft_BN_7500

theorem fok_BN_7501 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7501 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7499 fok_BN_7500

theorem fxok_BN_7501 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7501 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7499 fxok_BN_7500

@[expose] def ft_BN_7502 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7498 ft_BN_7501

theorem fok_BN_7502 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7502 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7498 fok_BN_7501

theorem fxok_BN_7502 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7502 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7498 fxok_BN_7501

@[expose] def ft_BN_7503 : FiniteInitTree4 := .split 3 ⟨false, 15249993, 32000000⟩ ft_BN_7497 ft_BN_7502

theorem fok_BN_7503 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7503 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7497 fok_BN_7502

theorem fxok_BN_7503 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7503 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨15249993, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15249993, 32000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7497 fxok_BN_7502

@[expose] def ft_BN_7504 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_7492 ft_BN_7503

theorem fok_BN_7504 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7504 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7492 fok_BN_7503

theorem fxok_BN_7504 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7504 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7492 fxok_BN_7503

@[expose] def ft_BN_7505 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_7483 ft_BN_7504

theorem fok_BN_7505 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7505 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7483 fok_BN_7504

theorem fxok_BN_7505 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7505 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7483 fxok_BN_7504

@[expose] def ft_BN_7506 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7466 ft_BN_7505

theorem fok_BN_7506 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7506 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7466 fok_BN_7505

theorem fxok_BN_7506 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ } ft_BN_7506 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7466 fxok_BN_7505

@[expose] def ft_BN_7507 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk)) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk)))

theorem fok_BN_7507 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7507 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7507 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7507 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7508 : FiniteInitTree4 :=
  (.split 0 ⟨false, 73, 64⟩ (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) .leafOk) (.split 3 ⟨false, 15315211, 32000000⟩ (.split 1 ⟨false, 17511597, 64000000⟩ .leafOk .leafOk) .leafOk))

theorem fok_BN_7508 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7508 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7508 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7508 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7509 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_7507 ft_BN_7508

theorem fok_BN_7509 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7509 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7507 fok_BN_7508

theorem fxok_BN_7509 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7509 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7507 fxok_BN_7508

@[expose] def ft_BN_7510 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_7510 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7510 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7510 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7510 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7511 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)

theorem fok_BN_7511 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7511 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7511 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7511 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7512 : FiniteInitTree4 := .split 2 ⟨false, 2967, 5120⟩ ft_BN_7510 ft_BN_7511

theorem fok_BN_7512 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7512 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7510 fok_BN_7511

theorem fxok_BN_7512 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7512 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 2967, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 2967, 5120⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7510 fxok_BN_7511

@[expose] def ft_BN_7513 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ .leafEmpty (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafEmpty .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty))))

theorem fok_BN_7513 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7513 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7513 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7513 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7514 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7512 ft_BN_7513

theorem fok_BN_7514 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7514 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7512 fok_BN_7513

theorem fxok_BN_7514 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7514 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7512 fxok_BN_7513

@[expose] def ft_BN_7515 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 35944857, 128000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 729, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_7515 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7515 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7515 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7515 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7516 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_7514 ft_BN_7515

theorem fok_BN_7516 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7516 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7514 fok_BN_7515

theorem fxok_BN_7516 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7516 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7514 fxok_BN_7515

@[expose] def ft_BN_7517 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk (.split 2 ⟨false, 5911, 10240⟩ .leafEmpty .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk))

theorem fok_BN_7517 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7517 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7517 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7517 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7518 : FiniteInitTree4 :=
  (.split 2 ⟨false, 2967, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ (.split 2 ⟨false, 5957, 10240⟩ .leafOk .leafOk) .leafEmpty) .leafEmpty)))

theorem fok_BN_7518 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7518 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7518 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7518 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7519 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7517 ft_BN_7518

theorem fok_BN_7519 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7519 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7517 fok_BN_7518

theorem fxok_BN_7519 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7519 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7517 fxok_BN_7518

@[expose] def ft_BN_7520 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 2967, 5120⟩ (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 35944857, 128000000⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 0 ⟨false, 731, 640⟩ .leafOk .leafOk)) .leafEmpty)

theorem fok_BN_7520 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7520 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7520 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7520 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7521 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_7519 ft_BN_7520

theorem fok_BN_7521 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7521 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7519 fok_BN_7520

theorem fxok_BN_7521 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7521 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7519 fxok_BN_7520

@[expose] def ft_BN_7522 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_7516 ft_BN_7521

theorem fok_BN_7522 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7522 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7516 fok_BN_7521

theorem fxok_BN_7522 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7522 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7516 fxok_BN_7521

@[expose] def ft_BN_7523 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7523 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7523 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7523 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7523 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7524 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7524 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7524 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7524 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7524 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7525 : FiniteInitTree4 :=
  (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafEmpty .leafOk))))

theorem fok_BN_7525 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7525 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7525 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7525 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7526 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_7524 ft_BN_7525

theorem fok_BN_7526 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7526 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7524 fok_BN_7525

theorem fxok_BN_7526 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7526 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7524 fxok_BN_7525

@[expose] def ft_BN_7527 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7523 ft_BN_7526

theorem fok_BN_7527 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7527 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7523 fok_BN_7526

theorem fxok_BN_7527 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7527 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7523 fxok_BN_7526

@[expose] def ft_BN_7528 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 3013, 5120⟩ (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty) .leafEmpty) (.split 0 ⟨false, 729, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) .leafEmpty))))

theorem fok_BN_7528 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7528 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7528 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7528 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7529 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_7527 ft_BN_7528

theorem fok_BN_7529 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7529 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7527 fok_BN_7528

theorem fxok_BN_7529 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7529 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7527 fxok_BN_7528

@[expose] def ft_BN_7530 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk)

theorem fok_BN_7530 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7530 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7530 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7530 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7531 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6003, 10240⟩ .leafEmpty (.split 0 ⟨false, 1461, 1280⟩ .leafEmpty .leafOk))) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7531 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7531 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7531 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7531 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7532 : FiniteInitTree4 :=
  (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)) (.split 3 ⟨false, 30597813, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk (.split 2 ⟨false, 6049, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty)))

theorem fok_BN_7532 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7532 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7532 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7532 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7533 : FiniteInitTree4 := .split 2 ⟨false, 3013, 5120⟩ ft_BN_7531 ft_BN_7532

theorem fok_BN_7533 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7533 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7531 fok_BN_7532

theorem fxok_BN_7533 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7533 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 3013, 5120⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 3013, 5120⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7531 fxok_BN_7532

@[expose] def ft_BN_7534 : FiniteInitTree4 := .split 1 ⟨false, 18126039, 64000000⟩ ft_BN_7530 ft_BN_7533

theorem fok_BN_7534 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7534 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7530 fok_BN_7533

theorem fxok_BN_7534 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ } ft_BN_7534 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 18126039, 64000000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 18126039, 64000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7530 fxok_BN_7533

@[expose] def ft_BN_7535 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18126039, 64000000⟩ (.split 2 ⟨false, 3013, 5120⟩ .leafOk .leafOk) (.split 2 ⟨false, 3013, 5120⟩ .leafEmpty (.split 0 ⟨false, 731, 640⟩ (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafOk .leafEmpty) .leafEmpty) (.split 3 ⟨false, 30663031, 64000000⟩ (.split 1 ⟨false, 36559299, 128000000⟩ .leafEmpty .leafEmpty) .leafEmpty))))

theorem fok_BN_7535 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7535 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7535 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7535 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7536 : FiniteInitTree4 := .split 3 ⟨false, 15315211, 32000000⟩ ft_BN_7534 ft_BN_7535

theorem fok_BN_7536 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7536 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7534 fok_BN_7535

theorem fxok_BN_7536 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7536 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨15315211, 32000000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨15315211, 32000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7534 fxok_BN_7535

@[expose] def ft_BN_7537 : FiniteInitTree4 := .split 0 ⟨false, 73, 64⟩ ft_BN_7529 ft_BN_7536

theorem fok_BN_7537 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7537 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7529 fok_BN_7536

theorem fxok_BN_7537 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7537 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨73, 64⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨73, 64⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7529 fxok_BN_7536

@[expose] def ft_BN_7538 : FiniteInitTree4 := .split 2 ⟨false, 299, 512⟩ ft_BN_7522 ft_BN_7537

theorem fok_BN_7538 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7538 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7522 fok_BN_7537

theorem fxok_BN_7538 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7538 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 299, 512⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 299, 512⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7522 fxok_BN_7537

@[expose] def ft_BN_7539 : FiniteInitTree4 := .split 1 ⟨false, 8909409, 32000000⟩ ft_BN_7509 ft_BN_7538

theorem fok_BN_7539 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7539 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7509 fok_BN_7538

theorem fxok_BN_7539 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7539 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 8909409, 32000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 8909409, 32000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7509 fxok_BN_7538

@[expose] def ft_BN_7540 : FiniteInitTree4 := .split 3 ⟨false, 7641301, 16000000⟩ ft_BN_7506 ft_BN_7539

theorem fok_BN_7540 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7540 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7506 fok_BN_7539

theorem fxok_BN_7540 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨767391, 1600000⟩ } ft_BN_7540 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨1902173, 4000000⟩, mu := ⟨7641301, 16000000⟩ }) (bR := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 2150547, 8000000⟩, bu := ⟨false, 921663, 3200000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 759, 1280⟩, ml := ⟨7641301, 16000000⟩, mu := ⟨767391, 1600000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7506 fxok_BN_7539

end BerryEsseen.Data.Finite12To14.Floor12

end
