module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor14.InitBNStages
public import BerryEsseen.Certificates.Data.Finite12To14.Floor14.InitBNExport
public import BerryEsseen.Certificates.Data.Finite12To14.Floor14.InitBNExtra

public section

namespace BerryEsseen.Data.Finite12To14.Floor14

open BerryEsseen.FiniteAcq

@[expose] def initChainBN_final : FiniteInitStageSpec :=
  { rawIn := (some ⟨115036361, 100000000⟩), dIn := (some ⟨116693533, 100000000⟩), rawTarget := ⟨115035901, 100000000⟩, dTarget := ⟨116693199, 100000000⟩,
    tree := ft_BN_138 }

@[expose] def initChainBN : FiniteInitChainSpec := {
  N := 14, K := ⟨0, 1⟩, rNeg := ⟨12, 5⟩, rPos := ⟨12, 5⟩, cap := ⟨519, 1250⟩,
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
    fok_BN_138

theorem initExtraBN_ok : checkInitExtraExports15To19 initChainBN (some ⟨93, 250⟩) extraExports_BN = true :=
  checkInitExtraExports15To19_of_parts (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    stages_BN_ok
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    fxok_BN_138

end BerryEsseen.Data.Finite12To14.Floor14

end
