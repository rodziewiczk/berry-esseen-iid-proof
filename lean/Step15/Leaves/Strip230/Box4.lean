module

public import Step15.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip230

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (23/84), (11/40), (-3/4), (-6532928153/10000000000), (8646711803/5000000000), (1562500000000000000/21616779507519968559), 2⟩],
   [⟨5, (23/84), (11/40), (-1/2), (-3507705827/10000000000), (8646711803/5000000000), (1562500000000000000/7205593169173322853), 3⟩],
   (1382361750/1564037743)⟩

theorem checked18 : input18.check 15 strip230Cell18 strip230Box4.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (23/84), (11/40), (-1/2), (-3507705827/10000000000), (8646711803/5000000000), (1562500000000000000/7205593169173322853), 3⟩],
   [⟨5, (23/84), (11/40), 0, (439138889/2000000000), (8646711803/5000000000), (10937500000000000000/21616779507519968559), 4⟩],
   (254834310738267899667/156403774300000000000)⟩

theorem checked19 : input19.check 15 strip230Cell19 strip230Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip230Box4.domain 15)
  | 18 => some ⟨strip230Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip230Cell19, input19.certify checked19⟩
  | _ => none

theorem covers4 : strip230Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip230
