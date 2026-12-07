module

public import Seventeen.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip223

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (223/840), (4/15), (-1/2), (-867155961/2000000000), (18233059109/10000000000), (-31000000000000000000000/54699177322962310607337), 3⟩],
   [⟨4, (223/840), (4/15), 0, (323995703/10000000000), (18233059109/10000000000), (-16000000000000000000000/54699177322962310607337), 2⟩],
   (-89293383201671031920915829831244131387/90057801352075854010000000000000000000)⟩

theorem checked0 : input0.check 17 strip223Cell0 strip223Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (223/840), (4/15), 0, (323995703/10000000000), (18233059109/10000000000), (-16000000000000000000000/54699177322962310607337), 2⟩],
   [⟨4, (223/840), (4/15), (1/8), (389733637/2500000000), (18233059109/10000000000), (-12250000000000000000000/54699177322962310607337), 2⟩],
   (-14216417214638671875/18011560270415170802)⟩

theorem checked1 : input1.check 17 strip223Cell1 strip223Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (223/840), (4/15), (1/8), (389733637/2500000000), (18233059109/10000000000), (-12250000000000000000000/54699177322962310607337), 2⟩],
   [⟨4, (223/840), (4/15), (3/16), (545978873/2500000000), (18233059109/10000000000), (-10375000000000000000000/54699177322962310607337), 2⟩],
   (-4761215401645641524367213/6587084898894691036160000)⟩

theorem checked2 : input2.check 17 strip223Cell2 strip223Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip223Box0.domain 17)
  | 0 => some ⟨strip223Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip223Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip223Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip223Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip223
