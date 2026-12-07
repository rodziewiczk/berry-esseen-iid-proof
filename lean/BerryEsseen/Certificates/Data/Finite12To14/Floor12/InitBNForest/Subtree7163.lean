module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 7163. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_7097 : FiniteInitTree4 :=
  (.split 3 ⟨false, 7576083, 16000000⟩ (.split 1 ⟨false, 9523851, 32000000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 9523851, 32000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_7097 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7097 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7097 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7097 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7098 : FiniteInitTree4 :=
  (.split 2 ⟨false, 1633, 2560⟩ (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3243, 5120⟩ .leafOk .leafEmpty)))) .leafEmpty)

theorem fok_BN_7098 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7098 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7098 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7098 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7099 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7099 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7099 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7099 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7099 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7100 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7100 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨15119557, 32000000⟩ } ft_BN_7100 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7100 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨15119557, 32000000⟩ } ft_BN_7100 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7101 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30271723, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6463, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty (.split 3 ⟨false, 12115211, 25600000⟩ .leafEmpty (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafEmpty))) (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty .leafOk)) .leafEmpty)))

theorem fok_BN_7101 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7101 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7101 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7101 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7102 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30271723, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_7102 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7102 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7102 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7102 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7103 : FiniteInitTree4 := .split 2 ⟨false, 3243, 5120⟩ ft_BN_7101 ft_BN_7102

theorem fok_BN_7103 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7103 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7101 fok_BN_7102

theorem fxok_BN_7103 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7103 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7101 fxok_BN_7102

@[expose] def ft_BN_7104 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7104 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7104 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7104 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7104 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7105 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7103 ft_BN_7104

theorem fok_BN_7105 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7105 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7103 fok_BN_7104

theorem fxok_BN_7105 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7105 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7103 fxok_BN_7104

@[expose] def ft_BN_7106 : FiniteInitTree4 := .split 3 ⟨false, 15119557, 32000000⟩ ft_BN_7100 ft_BN_7105

theorem fok_BN_7106 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7106 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨15119557, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7100 fok_BN_7105

theorem fxok_BN_7106 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7106 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨15119557, 32000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨15119557, 32000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7100 fxok_BN_7105

@[expose] def ft_BN_7107 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7099 ft_BN_7106

theorem fok_BN_7107 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7107 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7099 fok_BN_7106

theorem fxok_BN_7107 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7107 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7099 fxok_BN_7106

@[expose] def ft_BN_7108 : FiniteInitTree4 :=
  (.split 0 ⟨false, 367, 320⟩ .leafEmpty (.split 3 ⟨false, 15119557, 32000000⟩ .leafEmpty (.split 1 ⟨false, 19354923, 64000000⟩ .leafEmpty .leafEmpty)))

theorem fok_BN_7108 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7108 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7108 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7108 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7109 : FiniteInitTree4 := .split 2 ⟨false, 1633, 2560⟩ ft_BN_7107 ft_BN_7108

theorem fok_BN_7109 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7109 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7107 fok_BN_7108

theorem fxok_BN_7109 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7109 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7107 fxok_BN_7108

@[expose] def ft_BN_7110 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_7098 ft_BN_7109

theorem fok_BN_7110 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7110 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7098 fok_BN_7109

theorem fxok_BN_7110 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ } ft_BN_7110 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7098 fxok_BN_7109

@[expose] def ft_BN_7111 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7111 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7111 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7111 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7111 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7112 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3243, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafOk))) .leafEmpty))

theorem fok_BN_7112 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7112 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7112 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7112 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7113 : FiniteInitTree4 :=
  (.split 1 ⟨false, 18740481, 64000000⟩ .leafEmpty (.split 2 ⟨false, 3243, 5120⟩ (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafOk)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 37788183, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk)))) .leafEmpty))

theorem fok_BN_7113 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7113 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7113 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7113 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7114 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7112 ft_BN_7113

theorem fok_BN_7114 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7114 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7112 fok_BN_7113

theorem fxok_BN_7114 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7114 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7112 fxok_BN_7113

@[expose] def ft_BN_7115 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7111 ft_BN_7114

theorem fok_BN_7115 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7115 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7111 fok_BN_7114

theorem fxok_BN_7115 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7115 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7111 fxok_BN_7114

@[expose] def ft_BN_7116 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7116 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7116 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7116 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7116 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7117 : FiniteInitTree4 := .split 2 ⟨false, 1633, 2560⟩ ft_BN_7115 ft_BN_7116

theorem fok_BN_7117 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7117 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7115 fok_BN_7116

theorem fxok_BN_7117 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7117 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7115 fxok_BN_7116

@[expose] def ft_BN_7118 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7118 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7118 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7118 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7118 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7119 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafEmpty) .leafEmpty)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_7119 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7119 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7119 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7119 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7120 : FiniteInitTree4 :=
  (.split 0 ⟨false, 733, 640⟩ (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty (.split 2 ⟨false, 6509, 10240⟩ (.split 0 ⟨false, 1467, 1280⟩ .leafOk .leafOk) .leafEmpty))))

theorem fok_BN_7120 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7120 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7120 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7120 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7121 : FiniteInitTree4 := .split 2 ⟨false, 3243, 5120⟩ ft_BN_7119 ft_BN_7120

theorem fok_BN_7121 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7121 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7119 fok_BN_7120

theorem fxok_BN_7121 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7121 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7119 fxok_BN_7120

@[expose] def ft_BN_7122 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7122 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7122 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7122 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7122 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7123 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7121 ft_BN_7122

theorem fok_BN_7123 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7123 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7121 fok_BN_7122

theorem fxok_BN_7123 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7123 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7121 fxok_BN_7122

@[expose] def ft_BN_7124 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7118 ft_BN_7123

theorem fok_BN_7124 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7124 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7118 fok_BN_7123

theorem fxok_BN_7124 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7124 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7118 fxok_BN_7123

@[expose] def ft_BN_7125 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk) .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk) .leafEmpty))

theorem fok_BN_7125 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7125 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7125 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7125 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7126 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6463, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60641273, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafOk) (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60641273, 128000000⟩ .leafOk (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafOk)))) .leafOk)

theorem fok_BN_7126 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ } ft_BN_7126 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7126 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ } ft_BN_7126 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7127 : FiniteInitTree4 :=
  (.split 1 ⟨false, 307221, 1024000⟩ (.split 2 ⟨false, 6463, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ (.split 3 ⟨false, 60706491, 128000000⟩ .leafOk .leafOk) (.split 3 ⟨false, 60706491, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafOk) .leafOk)) (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60706491, 128000000⟩ (.split 1 ⟨false, 76498029, 256000000⟩ .leafOk .leafOk) .leafOk))) (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk))

theorem fok_BN_7127 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7127 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7127 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7127 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7128 : FiniteInitTree4 := .split 3 ⟨false, 30336941, 64000000⟩ ft_BN_7126 ft_BN_7127

theorem fok_BN_7128 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7128 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7126 fok_BN_7127

theorem fxok_BN_7128 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7128 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨30336941, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨30336941, 64000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7126 fxok_BN_7127

@[expose] def ft_BN_7129 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7125 ft_BN_7128

theorem fok_BN_7129 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7129 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7125 fok_BN_7128

theorem fxok_BN_7129 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7129 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7125 fxok_BN_7128

@[expose] def ft_BN_7130 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty .leafEmpty)) (.split 3 ⟨false, 30336941, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty .leafOk) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafOk)))

theorem fok_BN_7130 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7130 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7130 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7130 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7131 : FiniteInitTree4 := .split 2 ⟨false, 3243, 5120⟩ ft_BN_7129 ft_BN_7130

theorem fok_BN_7131 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7131 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7129 fok_BN_7130

theorem fxok_BN_7131 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7131 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7129 fxok_BN_7130

@[expose] def ft_BN_7132 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7132 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7132 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7132 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7132 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7133 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7131 ft_BN_7132

theorem fok_BN_7133 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7133 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7131 fok_BN_7132

theorem fxok_BN_7133 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7133 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7131 fxok_BN_7132

@[expose] def ft_BN_7134 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk))) (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk)) (.split 1 ⟨false, 307221, 1024000⟩ .leafOk (.split 2 ⟨false, 6463, 10240⟩ .leafOk .leafOk))))

theorem fok_BN_7134 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7134 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7134 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7134 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7135 : FiniteInitTree4 :=
  (.split 0 ⟨false, 147, 128⟩ .leafOk (.split 3 ⟨false, 30402159, 64000000⟩ .leafOk (.split 1 ⟨false, 307221, 1024000⟩ .leafOk .leafOk)))

theorem fok_BN_7135 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7135 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7135 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7135 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7136 : FiniteInitTree4 := .split 2 ⟨false, 3243, 5120⟩ ft_BN_7134 ft_BN_7135

theorem fok_BN_7136 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7136 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7134 fok_BN_7135

theorem fxok_BN_7136 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7136 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7134 fxok_BN_7135

@[expose] def ft_BN_7137 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_7137 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7137 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7137 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7137 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7138 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 39017067, 128000000⟩ (.split 2 ⟨false, 6509, 10240⟩ (.split 0 ⟨false, 1469, 1280⟩ .leafEmpty .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_7138 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7138 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7138 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7138 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7139 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 39017067, 128000000⟩ (.split 2 ⟨false, 6509, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty .leafOk) .leafOk) .leafEmpty) (.split 1 ⟨false, 39017067, 128000000⟩ (.split 2 ⟨false, 6509, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk) .leafOk) .leafEmpty))

theorem fok_BN_7139 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7139 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7139 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7139 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7140 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7138 ft_BN_7139

theorem fok_BN_7140 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7140 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7138 fok_BN_7139

theorem fxok_BN_7140 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7140 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7138 fxok_BN_7139

@[expose] def ft_BN_7141 : FiniteInitTree4 := .split 2 ⟨false, 3243, 5120⟩ ft_BN_7137 ft_BN_7140

theorem fok_BN_7141 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7141 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7137 fok_BN_7140

theorem fxok_BN_7141 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7141 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 3243, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3243, 5120⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7137 fxok_BN_7140

@[expose] def ft_BN_7142 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7136 ft_BN_7141

theorem fok_BN_7142 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7142 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7136 fok_BN_7141

theorem fxok_BN_7142 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7142 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7136 fxok_BN_7141

@[expose] def ft_BN_7143 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7133 ft_BN_7142

theorem fok_BN_7143 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7143 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7133 fok_BN_7142

theorem fxok_BN_7143 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7143 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7133 fxok_BN_7142

@[expose] def ft_BN_7144 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7124 ft_BN_7143

theorem fok_BN_7144 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7144 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7124 fok_BN_7143

theorem fxok_BN_7144 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7144 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7124 fxok_BN_7143

@[expose] def ft_BN_7145 : FiniteInitTree4 :=
  (.split 3 ⟨false, 607391, 1280000⟩ .leafEmpty (.split 1 ⟨false, 19354923, 64000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_7145 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7145 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7145 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7145 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7146 : FiniteInitTree4 :=
  (.split 1 ⟨false, 19354923, 64000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_7146 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7146 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7146 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ } ft_BN_7146 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7147 : FiniteInitTree4 :=
  (.split 2 ⟨false, 3289, 5120⟩ (.split 0 ⟨false, 147, 128⟩ .leafEmpty (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 307221, 1024000⟩ .leafEmpty .leafOk))) .leafEmpty)

theorem fok_BN_7147 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7147 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7147 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7147 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7148 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 39017067, 128000000⟩ (.split 2 ⟨false, 1311, 2048⟩ (.split 0 ⟨false, 1469, 1280⟩ (.split 3 ⟨false, 60836927, 128000000⟩ .leafEmpty (.split 1 ⟨false, 77726913, 256000000⟩ .leafEmpty .leafEmpty)) .leafOk) (.split 0 ⟨false, 1469, 1280⟩ .leafEmpty (.split 3 ⟨false, 60836927, 128000000⟩ .leafEmpty (.split 1 ⟨false, 77726913, 256000000⟩ .leafEmpty .leafOk)))) .leafEmpty))

theorem fok_BN_7148 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7148 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7148 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7148 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7149 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30402159, 64000000⟩ (.split 1 ⟨false, 39017067, 128000000⟩ (.split 2 ⟨false, 1311, 2048⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk .leafOk)) .leafEmpty) (.split 1 ⟨false, 39017067, 128000000⟩ (.split 2 ⟨false, 1311, 2048⟩ .leafOk .leafOk) (.split 2 ⟨false, 1311, 2048⟩ .leafOk (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60836927, 128000000⟩ (.split 1 ⟨false, 15668271, 51200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 51200000⟩ .leafOk .leafEmpty))))))

theorem fok_BN_7149 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7149 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7149 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7149 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7150 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7148 ft_BN_7149

theorem fok_BN_7150 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7150 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7148 fok_BN_7149

theorem fxok_BN_7150 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7150 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7148 fxok_BN_7149

@[expose] def ft_BN_7151 : FiniteInitTree4 :=
  (.split 3 ⟨false, 30402159, 64000000⟩ .leafEmpty (.split 1 ⟨false, 39017067, 128000000⟩ .leafEmpty .leafEmpty))

theorem fok_BN_7151 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7151 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7151 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7151 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7152 : FiniteInitTree4 :=
  (.split 1 ⟨false, 39017067, 128000000⟩ .leafEmpty .leafEmpty)

theorem fok_BN_7152 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨30402159, 64000000⟩ } ft_BN_7152 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7152 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨30402159, 64000000⟩ } ft_BN_7152 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7153 : FiniteInitTree4 :=
  (.split 1 ⟨false, 39017067, 128000000⟩ .leafEmpty (.split 2 ⟨false, 6601, 10240⟩ (.split 0 ⟨false, 1471, 1280⟩ .leafOk (.split 3 ⟨false, 60836927, 128000000⟩ (.split 1 ⟨false, 15668271, 51200000⟩ .leafOk .leafEmpty) (.split 1 ⟨false, 15668271, 51200000⟩ .leafOk .leafOk))) (.split 0 ⟨false, 1471, 1280⟩ .leafEmpty (.split 3 ⟨false, 60836927, 128000000⟩ (.split 1 ⟨false, 15668271, 51200000⟩ .leafEmpty .leafEmpty) (.split 1 ⟨false, 15668271, 51200000⟩ .leafEmpty .leafOk)))))

theorem fok_BN_7153 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨30402159, 64000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7153 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_7153 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨30402159, 64000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7153 = true := by
  prawitz_kernel_rfl

@[expose] def ft_BN_7154 : FiniteInitTree4 := .split 3 ⟨false, 30402159, 64000000⟩ ft_BN_7152 ft_BN_7153

theorem fok_BN_7154 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7154 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨30402159, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨30402159, 64000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7152 fok_BN_7153

theorem fxok_BN_7154 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7154 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨30402159, 64000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨30402159, 64000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7152 fxok_BN_7153

@[expose] def ft_BN_7155 : FiniteInitTree4 := .split 0 ⟨false, 147, 128⟩ ft_BN_7151 ft_BN_7154

theorem fok_BN_7155 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7155 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7151 fok_BN_7154

theorem fxok_BN_7155 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7155 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨147, 128⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨147, 128⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7151 fxok_BN_7154

@[expose] def ft_BN_7156 : FiniteInitTree4 := .split 2 ⟨false, 3289, 5120⟩ ft_BN_7150 ft_BN_7155

theorem fok_BN_7156 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7156 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7150 fok_BN_7155

theorem fxok_BN_7156 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7156 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 3289, 5120⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 3289, 5120⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7150 fxok_BN_7155

@[expose] def ft_BN_7157 : FiniteInitTree4 := .split 1 ⟨false, 19354923, 64000000⟩ ft_BN_7147 ft_BN_7156

theorem fok_BN_7157 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7157 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7147 fok_BN_7156

theorem fxok_BN_7157 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7157 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 19354923, 64000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 19354923, 64000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7147 fxok_BN_7156

@[expose] def ft_BN_7158 : FiniteInitTree4 := .split 3 ⟨false, 607391, 1280000⟩ ft_BN_7146 ft_BN_7157

theorem fok_BN_7158 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7158 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7146 fok_BN_7157

theorem fxok_BN_7158 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7158 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨607391, 1280000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨607391, 1280000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7146 fxok_BN_7157

@[expose] def ft_BN_7159 : FiniteInitTree4 := .split 0 ⟨false, 367, 320⟩ ft_BN_7145 ft_BN_7158

theorem fok_BN_7159 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7159 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7145 fok_BN_7158

theorem fxok_BN_7159 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7159 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨367, 320⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨367, 320⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7145 fxok_BN_7158

@[expose] def ft_BN_7160 : FiniteInitTree4 := .split 2 ⟨false, 1633, 2560⟩ ft_BN_7144 ft_BN_7159

theorem fok_BN_7160 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7160 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7144 fok_BN_7159

theorem fxok_BN_7160 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7160 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 1633, 2560⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 1633, 2560⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7144 fxok_BN_7159

@[expose] def ft_BN_7161 : FiniteInitTree4 := .split 1 ⟨false, 9523851, 32000000⟩ ft_BN_7117 ft_BN_7160

theorem fok_BN_7161 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7161 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7117 fok_BN_7160

theorem fxok_BN_7161 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7161 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 9523851, 32000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 9523851, 32000000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7117 fxok_BN_7160

@[expose] def ft_BN_7162 : FiniteInitTree4 := .split 3 ⟨false, 7576083, 16000000⟩ ft_BN_7110 ft_BN_7161

theorem fok_BN_7162 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7162 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7110 fok_BN_7161

theorem fxok_BN_7162 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7162 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨7576083, 16000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨7576083, 16000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7110 fxok_BN_7161

@[expose] def ft_BN_7163 : FiniteInitTree4 := .split 0 ⟨false, 183, 160⟩ ft_BN_7097 ft_BN_7162

theorem fok_BN_7163 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7163 = true :=
  checkInitExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fok_BN_7097 fok_BN_7162

theorem fxok_BN_7163 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨91, 80⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ } ft_BN_7163 = true :=
  checkExtraExportTree15To19_split (bL := { rl := ⟨91, 80⟩, ru := ⟨183, 160⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ }) (bR := { rl := ⟨183, 160⟩, ru := ⟨23, 20⟩, bl := ⟨false, 921663, 3200000⟩, bu := ⟨false, 307221, 1000000⟩, gl := ⟨false, 161, 256⟩, gu := ⟨false, 207, 320⟩, ml := ⟨3771737, 8000000⟩, mu := ⟨1902173, 4000000⟩ })
    (by prawitz_kernel_eq_rfl) fxok_BN_7097 fxok_BN_7162

end BerryEsseen.Data.Finite12To14.Floor12

end
