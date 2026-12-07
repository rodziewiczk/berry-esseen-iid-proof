module

public import Step16.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip246

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (41/140), (247/840), (-1/2), (-4632543537/10000000000), (18224538043/10000000000), (-1075000000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), 0, (60950819/1000000000), (18224538043/10000000000), (2000000000000000000000/12345654804003086413701), 2⟩],
   (111706000000/167922099729)⟩

theorem checked18 : input18.check 16 strip246Cell18 strip246Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (41/140), (247/840), 0, (60950819/1000000000), (18224538043/10000000000), (2000000000000000000000/12345654804003086413701), 2⟩],
   [⟨5, (41/140), (247/840), (1/4), (1582353711/5000000000), (18224538043/10000000000), (114500000000000000000000/382715298924095678824731), 3⟩],
   (2206193500000/1847143097019)⟩

theorem checked19 : input19.check 16 strip246Cell19 strip246Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(49/64),
   [0],
   [⟨5, (41/140), (247/840), (1/4), (1582353711/5000000000), (18224538043/10000000000), (114500000000000000000000/382715298924095678824731), 3⟩],
   [⟨5, (41/140), (247/840), (1/2), (44938563/80000000), (18224538043/10000000000), (167000000000000000000000/382715298924095678824731), 3⟩],
   (138263831585406583/93290055405000000)⟩

theorem checked20 : input20.check 16 strip246Cell20 strip246Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip246Box3.domain 16)
  | 18 => some ⟨strip246Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip246Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip246Cell20, input20.certify checked20⟩
  | _ => none

theorem covers3 : strip246Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip246
