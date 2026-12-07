module

public import Step15.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip230

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (23/84), (11/40), (-1/2), (-1151142561/2500000000), (8646711803/5000000000), (-3125000000000000000000/8646711801069263179109), 3⟩],
   [⟨4, (23/84), (11/40), 0, (340204421/10000000000), (8646711803/5000000000), (-625000000000000000000/8646711801069263179109), 2⟩],
   (-23346816678731697057972505458769913/107403749758973018750000000000000000)⟩

theorem checked9 : input9.check 15 strip230Cell9 strip230Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (23/84), (11/40), 0, (340204421/10000000000), (8646711803/5000000000), (-625000000000000000000/8646711801069263179109), 2⟩],
   [⟨4, (23/84), (11/40), (1/4), (575192903/2000000000), (8646711803/5000000000), (1562500000000000000/21616779507519968559), 2⟩],
   (502677000/1564037743)⟩

theorem checked10 : input10.check 15 strip230Cell10 strip230Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨4, (23/84), (11/40), (1/4), (575192903/2000000000), (8646711803/5000000000), (1562500000000000000/21616779507519968559), 2⟩],
   [⟨4, (23/84), (11/40), (1/2), (168294101/312500000), (8646711803/5000000000), (1562500000000000000/7205593169173322853), 3⟩],
   (121686820811767022553/312807548600000000000)⟩

theorem checked11 : input11.check 15 strip230Cell11 strip230Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip230Box2.domain 15)
  | 9 => some ⟨strip230Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip230Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip230Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip230Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip230
