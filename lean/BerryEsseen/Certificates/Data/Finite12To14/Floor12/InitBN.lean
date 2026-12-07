module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNStages
public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNExport
public import BerryEsseen.Certificates.Data.Finite12To14.Floor12.InitBNExtra

public section

namespace BerryEsseen.Data.Finite12To14.Floor12

open BerryEsseen.FiniteAcq

@[expose] def initChainBN_final : FiniteInitStageSpec :=
  { rawIn := (some ⟨118834943, 100000000⟩), dIn := (some ⟨141216089, 100000000⟩), rawTarget := ⟨113281283, 100000000⟩, dTarget := ⟨67521859, 50000000⟩,
    tree := ft_BN_8380 }

@[expose] def initChainBN : FiniteInitChainSpec := {
  N := 12, K := ⟨0, 1⟩, rNeg := ⟨12, 5⟩, rPos := ⟨12, 5⟩, cap := ⟨519, 1250⟩,
  root := root_BN,
  stages := initChainBN_stages,
  finalStage := initChainBN_final,
  panelExports := exports_BN }

theorem initChainBN_ok : checkInitChain15To19 initChainBN (some ⟨93, 250⟩) = true :=
  checkInitChain15To19_of_parts (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    stages_BN_ok (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    fok_BN_root

theorem initExtraBN_ok : checkInitExtraExports15To19 initChainBN (some ⟨93, 250⟩) extraExports_BN = true :=
  checkInitExtraExports15To19_of_parts (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    stages_BN_ok
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    fxok_BN_root

end BerryEsseen.Data.Finite12To14.Floor12

end
