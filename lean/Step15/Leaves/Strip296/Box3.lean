module

public import Step15.CountPlacement.Strip296

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip296

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (37/105), (593/1680), 0, 0, (18508808691/10000000000), (-3437500000000000000000/21593610136972718753741), 2⟩, ⟨5, (593/1680), (99/280), 0, 0, (4628971337/2500000000), (-21250000000000000000000/129611197421364387183511), 2⟩],
   [⟨5, (37/105), (99/280), (1/2), (4999963831/10000000000), (4628971337/2500000000), (5371093750000000000/50629374003323725029), 2⟩],
   (392716406250/1001602523279)⟩

theorem checked16 : input16.check 15 strip296Cell16 strip296Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (37/105), (99/280), (-1/2), (-448652637/1000000000), (4628971337/2500000000), (5371093750000000000/50629374003323725029), 2⟩],
   [⟨6, (37/105), (99/280), 0, (235987191/2500000000), (4628971337/2500000000), (6347656250000000000/16876458001107908343), 3⟩],
   (156048967011205074807/160256403724640000000)⟩

theorem checked17 : input17.check 15 strip296Cell17 strip296Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip296Box3.domain 15)
  | 16 => some ⟨strip296Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip296Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip296Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip296
