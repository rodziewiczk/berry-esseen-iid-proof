module

public import Step16.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip249

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input22 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (83/280), (25/84), (-1/2), (-4691376087/10000000000), (18288442257/10000000000), (-3437500000/24003580461), 2⟩],
   [⟨5, (83/280), (25/84), 0, (508706331/10000000000), (18288442257/10000000000), (10000000000000000000000/76811457492019202864373), 2⟩],
   (239370000000/444476868917)⟩

theorem checked22 : input22.check 16 strip249Cell22 strip249Box2.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (83/280), (25/84), 0, (508706331/10000000000), (18288442257/10000000000), (10000000000000000000000/76811457492019202864373), 2⟩],
   [⟨5, (83/280), (25/84), (1/4), (306083781/1000000000), (18288442257/10000000000), (20500000000000000000000/76811457492019202864373), 3⟩],
   (1416272500000/1333430606751)⟩

theorem checked23 : input23.check 16 strip249Cell23 strip249Box2.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(25/32),
   [0],
   [⟨5, (83/280), (25/84), (1/4), (306083781/1000000000), (18288442257/10000000000), (20500000000000000000000/76811457492019202864373), 3⟩],
   [⟨5, (83/280), (25/84), (1/2), (5521677449/10000000000), (18288442257/10000000000), (31000000000000000000000/76811457492019202864373), 3⟩],
   (38511886862382796247/26668612135020000000)⟩

theorem checked24 : input24.check 16 strip249Cell24 strip249Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip249Box2.domain 16)
  | 22 => some ⟨strip249Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip249Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip249Cell24, input24.certify checked24⟩
  | _ => none

theorem covers2 : strip249Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip249
