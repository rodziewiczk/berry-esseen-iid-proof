module

public import Eighteen.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip294

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨6, (7/20), (59/168), (-1/2), (-2489038411/5000000000), (2531490131/1250000000), (-3593750000000000000000/8860215457821677521509), 3⟩],
   [⟨6, (7/20), (589/1680), 0, 0, (20244030993/10000000000), (-906250000000000000000/5904509038923002278113), 2⟩, ⟨6, (589/1680), (59/168), 0, 0, (2531490131/1250000000), (-156250000000000000000/984468384202408613501), 2⟩],
   (-267539829154207757276165924943348531/542240081700415475000000000000000000)⟩

theorem checked0 : input0.check 18 strip294Cell0 strip294Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨6, (7/20), (589/1680), 0, 0, (20244030993/10000000000), (-906250000000000000000/5904509038923002278113), 2⟩, ⟨6, (589/1680), (59/168), 0, 0, (2531490131/1250000000), (-156250000000000000000/984468384202408613501), 2⟩],
   [⟨6, (7/20), (59/168), (1/4), (302314863/1250000000), (2531490131/1250000000), (-312500000000000000000/8860215457821677521509), 2⟩],
   (-13173248137500000/151827222876116333)⟩

theorem checked1 : input1.check 18 strip294Cell1 strip294Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨6, (7/20), (59/168), (1/4), (302314863/1250000000), (2531490131/1250000000), (-312500000000000000000/8860215457821677521509), 2⟩],
   [⟨6, (7/20), (59/168), (1/2), (990631807/2000000000), (2531490131/1250000000), (156250000000000000000/1772043091935984238987), 2⟩],
   (159580000000/434042336637)⟩

theorem checked2 : input2.check 18 strip294Cell2 strip294Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨7, (7/20), (59/168), (-1/2), (-289629857/625000000), (2531490131/1250000000), (156250000000000000000/1772043091935984238987), 2⟩],
   [⟨7, (7/20), (59/168), 0, (725696117/10000000000), (2531490131/1250000000), (593750000000000000000/1772043091935984238987), 3⟩],
   (72041950447869013/72340389439500000)⟩

theorem checked3 : input3.check 18 strip294Cell3 strip294Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip294Box0.domain 18)
  | 0 => some ⟨strip294Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip294Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip294Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip294Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip294Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip294
