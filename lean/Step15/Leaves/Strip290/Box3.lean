module

public import Step15.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip290

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (29/84), (83/240), 0, 0, (1842142661/1000000000), (-312500000000000000000/3070237768164650638481), 2⟩, ⟨5, (83/240), (97/280), 0, 0, (2303610361/1250000000), (-137500000000000000000/1290021801899039176779), 2⟩],
   [⟨5, (29/84), (97/280), (1/2), (5028275953/10000000000), (2303610361/1250000000), (664062500000000000000/4031318131782753416283), 2⟩],
   (904818600000/1516672249697)⟩

theorem checked16 : input16.check 15 strip290Cell16 strip290Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (29/84), (97/280), (-1/2), (-4278168743/10000000000), (2303610361/1250000000), (664062500000000000000/4031318131782753416283), 2⟩],
   [⟨6, (29/84), (97/280), 0, (305251353/2500000000), (2303610361/1250000000), (195312500000000000000/447924236864750379587), 3⟩],
   (35285811203806435251/34469823856750000000)⟩

theorem checked17 : input17.check 15 strip290Cell17 strip290Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip290Box3.domain 15)
  | 16 => some ⟨strip290Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip290Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip290Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip290
