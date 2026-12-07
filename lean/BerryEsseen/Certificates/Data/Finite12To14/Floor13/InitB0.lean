module

public import BerryEsseen.Certificates.Data.Finite12To14.Floor13.InitB0Stages
public import BerryEsseen.Certificates.Data.Finite12To14.Floor13.InitB0Export
public import BerryEsseen.Certificates.Data.Finite12To14.Floor13.InitB0Extra

public section

namespace BerryEsseen.Data.Finite12To14.Floor13

open BerryEsseen.FiniteAcq

@[expose] def initChainB0_final : FiniteInitStageSpec :=
  { rawIn := (some ⟨46290391, 50000000⟩), dIn := (some ⟨10067663, 10000000⟩), rawTarget := ⟨23147233, 25000000⟩, dTarget := ⟨50362887, 50000000⟩,
    tree := ft_B0_192 }

@[expose] def initChainB0 : FiniteInitChainSpec := {
  N := 13, K := ⟨0, 1⟩, rNeg := ⟨23, 10⟩, rPos := ⟨23, 10⟩, cap := ⟨1047, 2500⟩,
  root := root_B0,
  stages := initChainB0_stages,
  finalStage := initChainB0_final,
  panelExports := exports_B0 }

theorem initChainB0_ok : checkInitChain15To19 initChainB0 (some ⟨69, 200⟩) = true :=
  checkInitChain15To19_of_parts (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    stages_B0_ok (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    fok_B0_root

theorem initExtraB0_ok : checkInitExtraExports15To19 initChainB0 (some ⟨69, 200⟩) extraExports_B0 = true :=
  checkInitExtraExports15To19_of_parts (by prawitz_kernel_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    stages_B0_ok
    (by prawitz_kernel_eq_rfl) (by prawitz_kernel_eq_rfl)
    fxok_B0_root

end BerryEsseen.Data.Finite12To14.Floor13

end
