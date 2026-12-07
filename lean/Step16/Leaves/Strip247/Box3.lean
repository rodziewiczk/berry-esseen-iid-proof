module

public import Step16.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip247

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (247/840), (31/105), (-1/2), (-930634081/2000000000), (3649197719/2000000000), (-2937500000/23947860027), 2⟩],
   [⟨5, (247/840), (31/105), 0, (22991647/400000000), (3649197719/2000000000), (58000000000000000000000/383165760516095791440129), 2⟩],
   (41554632000000/66734157781421)⟩

theorem checked18 : input18.check 16 strip247Cell18 strip247Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (247/840), (31/105), 0, (22991647/400000000), (3649197719/2000000000), (58000000000000000000000/383165760516095791440129), 2⟩],
   [⟨5, (247/840), (31/105), (1/4), (3128961787/10000000000), (3649197719/2000000000), (110500000000000000000000/383165760516095791440129), 3⟩],
   (76742022000000/66734157781421)⟩

theorem checked19 : input19.check 16 strip247Cell19 strip247Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(25/32),
   [0],
   [⟨5, (247/840), (31/105), (1/4), (3128961787/10000000000), (3649197719/2000000000), (110500000000000000000000/383165760516095791440129), 3⟩],
   [⟨5, (247/840), (31/105), (1/2), (1116865439/2000000000), (3649197719/2000000000), (163000000000000000000000/383165760516095791440129), 4⟩],
   (616319047827351086841/417088486133881250000)⟩

theorem checked20 : input20.check 16 strip247Cell20 strip247Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip247Box3.domain 16)
  | 18 => some ⟨strip247Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip247Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip247Cell20, input20.certify checked20⟩
  | _ => none

theorem covers3 : strip247Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip247
