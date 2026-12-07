module

public import Step16.CountPlacement.Strip323

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip323

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [(-1/4), (10247/8192)],
   [⟨5, (323/840), (27/70), 0, (461392807/10000000000), (194705429/100000000), (-5125000000/8518362517), 4⟩],
   [⟨5, (323/840), (27/70), (1/2), (2823037029/5000000000), (194705429/100000000), (-2937500000/8518362517), 3⟩],
   (-1246474677657953568966729291188468202569/1228070251181565875270000000000000000000)⟩

theorem checked0 : input0.check 16 strip323Cell0 strip323Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (323/840), (27/70), (-1/2), (-1268684773/2500000000), (194705429/100000000), (-2937500000/8518362517), 3⟩],
   [⟨6, (323/840), (431/1120), 0, 0, (9731061539/5000000000), (-250000000/3096246853), 2⟩, ⟨6, (431/1120), (647/1680), 0, 0, (19464937371/10000000000), (-4250000000/51095460591), 2⟩, ⟨6, (647/1680), (37/96), 0, 0, (9733871989/5000000000), (-625000000/7300403991), 2⟩, ⟨6, (37/96), (27/70), 0, 0, (194705429/100000000), (-750000000/8518362517), 2⟩],
   (-622093738000000000/2612915428045884841)⟩

theorem checked1 : input1.check 16 strip323Cell1 strip323Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (323/840), (431/1120), 0, 0, (9731061539/5000000000), (-250000000/3096246853), 2⟩, ⟨6, (431/1120), (647/1680), 0, 0, (19464937371/10000000000), (-4250000000/51095460591), 2⟩, ⟨6, (647/1680), (37/96), 0, 0, (9733871989/5000000000), (-625000000/7300403991), 2⟩, ⟨6, (37/96), (27/70), 0, 0, (194705429/100000000), (-750000000/8518362517), 2⟩],
   [⟨6, (323/840), (27/70), (1/2), (2464199583/5000000000), (194705429/100000000), (920000000000000000000/5451752012001362938003), 2⟩],
   (69896040000000/116054576737649)⟩

theorem checked2 : input2.check 16 strip323Cell2 strip323Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (323/840), (27/70), (-1/2), (-2239028393/5000000000), (194705429/100000000), (920000000000000000000/5451752012001362938003), 2⟩],
   [⟨7, (323/840), (27/70), 0, (188720297/2000000000), (194705429/100000000), (2320000000000000000000/5451752012001362938003), 3⟩],
   (132411861003265175619/145068220922061250000)⟩

theorem checked3 : input3.check 16 strip323Cell3 strip323Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip323Box0.domain 16)
  | 0 => some ⟨strip323Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip323Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip323Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip323Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip323Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip323
