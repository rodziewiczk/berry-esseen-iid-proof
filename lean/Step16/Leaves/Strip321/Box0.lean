module

public import Step16.CountPlacement.Strip321

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip321

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [(-1/8), (12179/8192)],
   [⟨5, (107/280), (23/60), 0, (408694337/10000000000), (3889587239/2000000000), (-531250000/911622009), 3⟩],
   [⟨5, (107/280), (23/60), (1/2), (2792858239/5000000000), (3889587239/2000000000), (-296875000/911622009), 2⟩],
   (-6145668059755580014591818598740397757/6488471630393647160000000000000000000)⟩

theorem checked0 : input0.check 16 strip321Cell0 strip321Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (107/280), (23/60), (-1/2), (-158659549/312500000), (3889587239/2000000000), (-296875000/911622009), 2⟩],
   [⟨6, (107/280), (257/672), 0, 0, (19439331609/10000000000), (-3125000000/51028245471), 2⟩, ⟨6, (257/672), (643/1680), 0, 0, (19442207517/10000000000), (-6500000000/102071589459), 2⟩, ⟨6, (643/1680), (429/1120), 0, 0, (19445075711/10000000000), (-2250000000/34028882489), 2⟩, ⟨6, (429/1120), (23/60), 0, 0, (3889587239/2000000000), (-62500000/911622009), 2⟩],
   (-262227417625000000/1459906116838570611)⟩

theorem checked1 : input1.check 16 strip321Cell1 strip321Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [(-3/8), (4583/4096)],
   [⟨6, (107/280), (257/672), 0, 0, (19439331609/10000000000), (-3125000000/51028245471), 2⟩, ⟨6, (257/672), (643/1680), 0, 0, (19442207517/10000000000), (-6500000000/102071589459), 2⟩, ⟨6, (643/1680), (429/1120), 0, 0, (19445075711/10000000000), (-2250000000/34028882489), 2⟩, ⟨6, (429/1120), (23/60), 0, 0, (3889587239/2000000000), (-62500000/911622009), 2⟩],
   [⟨6, (107/280), (23/60), (1/2), (2468969599/5000000000), (3889587239/2000000000), (11000000000000000000000/58343808588014585952147), 3⟩],
   (12064248000000/17989404427889)⟩

theorem checked2 : input2.check 16 strip321Cell2 strip321Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (107/280), (23/60), (-1/2), (-4411360403/10000000000), (3889587239/2000000000), (11000000000000000000000/58343808588014585952147), 3⟩],
   [⟨7, (107/280), (23/60), 0, (1030362293/10000000000), (3889587239/2000000000), (2000000000000000000000/4487985276001121996319), 3⟩],
   (54481603062143207097/56216888837153125000)⟩

theorem checked3 : input3.check 16 strip321Cell3 strip321Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip321Box0.domain 16)
  | 0 => some ⟨strip321Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip321Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip321Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip321Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip321Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip321
