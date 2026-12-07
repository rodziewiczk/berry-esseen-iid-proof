module

public import Step16.CountPlacement.Strip295

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip295

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (59/168), (37/105), (-1/2), (-4694907083/10000000000), (2388559277/1250000000), (-59750000000/100319489613), 3⟩],
   [⟨5, (59/168), (197/560), 0, 0, (9550550257/5000000000), (-1375000000/4178365737), 2⟩, ⟨5, (197/560), (37/105), 0, 0, (2388559277/1250000000), (-33500000000/100319489613), 2⟩],
   (-14932842511000718577386596335956649/14832179952449129750000000000000000)⟩

theorem checked0 : input0.check 16 strip295Cell0 strip295Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [(-1/4), (10753/8192)],
   [⟨5, (59/168), (197/560), 0, 0, (9550550257/5000000000), (-1375000000/4178365737), 2⟩, ⟨5, (197/560), (37/105), 0, 0, (2388559277/1250000000), (-33500000000/100319489613), 2⟩],
   [⟨5, (59/168), (37/105), (1/2), (1272076541/2500000000), (2388559277/1250000000), (-7250000000/100319489613), 2⟩],
   (-69463007549338937937858/115876405878508826171875)⟩

theorem checked1 : input1.check 16 strip295Cell1 strip295Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip295Box0.domain 16)
  | 0 => some ⟨strip295Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip295Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip295Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip295
