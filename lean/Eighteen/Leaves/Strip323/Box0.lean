module

public import Eighteen.CountPlacement.Strip323

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip323

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (323/840), (27/70), 0, (9409461/1000000000), (20651629377/10000000000), (-5500000000000000000000/12046783800751204772841), 3⟩],
   [⟨6, (323/840), (27/70), (1/2), (5232133107/10000000000), (20651629377/10000000000), (-7750000000000000000000/36140351402253614318523), 2⟩],
   (-13989519723654229921293626028737746497/20696505631168657161171875000000000000)⟩

theorem checked0 : input0.check 18 strip323Cell0 strip323Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (323/840), (27/70), (-1/2), (-319674121/625000000), (20651629377/10000000000), (-7750000000000000000000/36140351402253614318523), 2⟩],
   [⟨7, (323/840), (647/1680), 0, 0, (2580710477/1250000000), (3125000000000000000/95078807050465284431), 2⟩, ⟨7, (647/1680), (27/70), 0, 0, (20651629377/10000000000), (2000000000000000000/72280702819373507767), 2⟩],
   (1436220000000/10550416067059)⟩

theorem checked1 : input1.check 18 strip323Cell1 strip323Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (323/840), (647/1680), 0, 0, (2580710477/1250000000), (3125000000000000000/95078807050465284431), 2⟩, ⟨7, (647/1680), (27/70), 0, 0, (20651629377/10000000000), (2000000000000000000/72280702819373507767), 2⟩],
   [⟨7, (323/840), (27/70), (1/2), (990684519/2000000000), (20651629377/10000000000), (19500000000000000000/72280702819373507767), 3⟩],
   (23635305239894972253/29013644184412250000)⟩

theorem checked2 : input2.check 18 strip323Cell2 strip323Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip323Box0.domain 18)
  | 0 => some ⟨strip323Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip323Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip323Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip323Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip323
