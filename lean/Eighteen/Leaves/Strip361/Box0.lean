module

public import Eighteen.CountPlacement.Strip361

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip361

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (361/840), (241/560), 0, 0, (21006422123/10000000000), (-52250000000000000000000/147044954854650360753441), 2⟩, ⟨7, (241/560), (181/420), 0, 0, (10504979383/5000000000), (-53000000000000000000000/147069711333396928683243), 2⟩],
   [⟨7, (361/840), (181/420), (1/2), (202954913/400000000), (10504979383/5000000000), (-2000000000000000000000/16341079037044103187027), 2⟩],
   (-15869949847629911628094488422980765233/42762415504272639149650000000000000000)⟩

theorem checked0 : input0.check 18 strip361Cell0 strip361Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (361/840), (181/420), (-1/2), (-510373189/1000000000), (10504979383/5000000000), (-2000000000000000000000/16341079037044103187027), 2⟩],
   [⟨8, (361/840), (181/420), 0, (1289879/1000000000), (10504979383/5000000000), (53125000000000000000/459592848009781494239), 2⟩],
   (92995245000000/214005431272249)⟩

theorem checked1 : input1.check 18 strip361Cell1 strip361Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (361/840), (181/420), 0, (1289879/1000000000), (10504979383/5000000000), (53125000000000000000/459592848009781494239), 2⟩],
   [⟨8, (361/840), (181/420), (1/2), (311576859/625000000), (10504979383/5000000000), (162500000000000000000/459592848009781494239), 3⟩],
   (133714539457489249497/214005431272249000000)⟩

theorem checked2 : input2.check 18 strip361Cell2 strip361Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip361Box0.domain 18)
  | 0 => some ⟨strip361Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip361Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip361Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip361Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip361
