module

public import Step16.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip230

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨4, (23/84), (11/40), (-1/2), (-280726499/625000000), (178605711/100000000), (-1125000000/2232571387), 3⟩],
   [⟨4, (23/84), (11/40), (-3/8), (-1676144067/5000000000), (178605711/100000000), (-968750000/2232571387), 3⟩],
   (-349526384391057750721990861877164813/255951117996064526000000000000000000)⟩

theorem checked0 : input0.check 16 strip230Cell0 strip230Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [(3/2)],
   [⟨4, (23/84), (11/40), (-3/8), (-1676144067/5000000000), (178605711/100000000), (-968750000/2232571387), 3⟩],
   [⟨4, (23/84), (11/40), (-5/16), (-5538321/20000000), (178605711/100000000), (-890625000/2232571387), 3⟩],
   (-161342339379687500/127975558998032263)⟩

theorem checked1 : input1.check 16 strip230Cell1 strip230Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (23/84), (11/40), (-5/16), (-5538321/20000000), (178605711/100000000), (-890625000/2232571387), 3⟩],
   [⟨4, (23/84), (11/40), (-1/4), (-17422691/80000000), (178605711/100000000), (-812500000/2232571387), 3⟩],
   (-149169280010937500/127975558998032263)⟩

theorem checked2 : input2.check 16 strip230Cell2 strip230Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (23/84), (11/40), (-1/4), (-17422691/80000000), (178605711/100000000), (-812500000/2232571387), 3⟩],
   [⟨4, (23/84), (11/40), 0, (64017349/2500000000), (178605711/100000000), (-500000000/2232571387), 2⟩],
   (-91374351200000000/127975558998032263)⟩

theorem checked3 : input3.check 16 strip230Cell3 strip230Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (23/84), (11/40), 0, (64017349/2500000000), (178605711/100000000), (-500000000/2232571387), 2⟩],
   [⟨4, (23/84), (11/40), (1/16), (877146129/10000000000), (178605711/100000000), (-421875000/2232571387), 2⟩],
   (-8008484748296874264/11426389196252880625)⟩

theorem checked4 : input4.check 16 strip230Cell4 strip230Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip230Box0.domain 16)
  | 0 => some ⟨strip230Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip230Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip230Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip230Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip230Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip230Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip230
