module

public import Step15.CountPlacement.Strip409

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip409

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (409/840), (39/80), 0, 0, (19358864249/10000000000), (-625000000000000000000/3871772849135126348357), 2⟩, ⟨7, (39/80), (41/84), 0, 0, (19359427031/10000000000), (-4500000000000000000000/27103197840439936713337), 2⟩],
   [⟨7, (409/840), (41/84), (1/2), (2531556819/5000000000), (19359427031/10000000000), (195312500000000000000/2117437331708524329189), 2⟩],
   (92157450000000/293697551867329)⟩

theorem checked0 : input0.check 15 strip409Cell0 strip409Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (409/840), (41/84), (-1/2), (-4664542841/10000000000), (19359427031/10000000000), (195312500000000000000/2117437331708524329189), 2⟩],
   [⟨8, (409/840), (41/84), 0, (301144887/5000000000), (19359427031/10000000000), (742187500000000000000/2117437331708524329189), 3⟩],
   (3114662827927417641/7342438796683225000)⟩

theorem checked1 : input1.check 15 strip409Cell1 strip409Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip409Box0.domain 15)
  | 0 => some ⟨strip409Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip409Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip409Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip409
