module

public import Step16.CountPlacement.Strip296

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip296

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (37/105), (99/280), (-1/2), (-4679064837/10000000000), (9561562079/5000000000), (-20250000000/33465467273), 3⟩],
   [⟨5, (37/105), (593/1680), 0, 0, (9557907709/5000000000), (-17000000000/50179015467), 2⟩, ⟨5, (593/1680), (99/280), 0, 0, (9561562079/5000000000), (-11500000000/33465467273), 2⟩],
   (-584069742189904526800628394183348495691/562829551584045412680000000000000000000)⟩

theorem checked0 : input0.check 16 strip296Cell0 strip296Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [(-1/4), (10707/8192)],
   [⟨5, (37/105), (593/1680), 0, 0, (9557907709/5000000000), (-17000000000/50179015467), 2⟩, ⟨5, (593/1680), (99/280), 0, 0, (9561562079/5000000000), (-11500000000/33465467273), 2⟩],
   [⟨5, (37/105), (99/280), (1/2), (5097866407/10000000000), (9561562079/5000000000), (-2750000000/33465467273), 2⟩],
   (-1689872752587214301743/2829711169351661200000)⟩

theorem checked1 : input1.check 16 strip296Cell1 strip296Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip296Box0.domain 16)
  | 0 => some ⟨strip296Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip296Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip296Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip296
