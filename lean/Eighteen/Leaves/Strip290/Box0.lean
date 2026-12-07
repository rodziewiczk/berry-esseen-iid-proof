module

public import Eighteen.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip290

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0, (13973/8192)],
   [⟨5, (29/84), (97/280), 0, (75270161/1250000000), (4037565947/2000000000), (-865000000000000000000/1413148081147186120443), 3⟩],
   [⟨5, (29/84), (97/280), (1/2), (1145254321/2000000000), (4037565947/2000000000), (-515000000000000000000/1413148081147186120443), 3⟩],
   (-12983181438679528056395246638568288499/11008476166155569131250000000000000000)⟩

theorem checked0 : input0.check 18 strip290Cell0 strip290Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨6, (29/84), (97/280), (-1/2), (-624190303/1250000000), (4037565947/2000000000), (-515000000000000000000/1413148081147186120443), 3⟩],
   [⟨6, (29/84), (83/240), 0, 0, (630614431/312500000), (-125000000000000000000/1121092321685442475659), 2⟩, ⟨6, (83/240), (97/280), 0, 0, (4037565947/2000000000), (-55000000000000000000/471049360382395373481), 2⟩],
   (-623685043170000000/1761356186584891061)⟩

theorem checked1 : input1.check 18 strip290Cell1 strip290Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨6, (29/84), (83/240), 0, 0, (630614431/312500000), (-125000000000000000000/1121092321685442475659), 2⟩, ⟨6, (83/240), (97/280), 0, 0, (4037565947/2000000000), (-55000000000000000000/471049360382395373481), 2⟩],
   [⟨6, (29/84), (97/280), (1/4), (2445176579/10000000000), (4037565947/2000000000), (12500000000000000000/1766435101805630063423), 2⟩],
   (100535400000/1516672249697)⟩

theorem checked2 : input2.check 18 strip290Cell2 strip290Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨6, (29/84), (97/280), (1/4), (2445176579/10000000000), (4037565947/2000000000), (12500000000000000000/1766435101805630063423), 2⟩],
   [⟨6, (29/84), (97/280), (1/2), (993808139/2000000000), (4037565947/2000000000), (231250000000000000000/1766435101805630063423), 2⟩],
   (804283200000/1516672249697)⟩

theorem checked3 : input3.check 18 strip290Cell3 strip290Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨7, (29/84), (97/280), (-1/2), (-28141511/62500000), (4037565947/2000000000), (231250000000000000000/1766435101805630063423), 2⟩],
   [⟨7, (29/84), (97/280), 0, (451588379/5000000000), (4037565947/2000000000), (668750000000000000000/1766435101805630063423), 3⟩],
   (194456961258438369897/189584031212125000000)⟩

theorem checked4 : input4.check 18 strip290Cell4 strip290Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip290Box0.domain 18)
  | 0 => some ⟨strip290Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip290Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip290Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip290Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip290Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip290Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip290
