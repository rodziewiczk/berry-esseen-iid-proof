module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNDefs

/-! Both initializer checks for the complete subtree rooted at node 6295. -/

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def ft_BN_6295 : FiniteInitTree4 :=
  .leafEmpty

theorem fok_BN_6295 :
    checkInitExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN ⟨false, 1306044272401540360⟩ ⟨false, 1556948065442627438⟩ exports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_6295 = true := by
  prawitz_kernel_rfl

theorem fxok_BN_6295 :
    checkExtraExportTree15To19 12 ki_BN rneg_BN rpos_BN rmax_BN c0_BN cap_BN (some ⟨⟨false, 1370073612834288978⟩, ⟨false, 1370073612834288979⟩⟩) (some ⟨false, 1628110658045744126⟩) hcS_BN extraExports_BN { rl := ⟨11, 10⟩, ru := ⟨23, 20⟩, bl := ⟨false, 307221, 2000000⟩, bu := ⟨false, 921663, 4000000⟩, gl := ⟨false, 23, 40⟩, gu := ⟨false, 23, 32⟩, ml := ⟨467391, 1000000⟩, mu := ⟨967391, 2000000⟩ } ft_BN_6295 = true := by
  prawitz_kernel_rfl

end BerryEsseen.Data.Finite12To14.Floor12

end
