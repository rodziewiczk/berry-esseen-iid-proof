module

public import Step15.CountPlacement.Strip273

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip273

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (13/40), (137/420), 0, (7322853/312500000), (4539310067/2500000000), (78125000000000000000/1323965436471156268419), 2⟩],
   [⟨5, (13/40), (137/420), (1/4), (2778994133/10000000000), (4539310067/2500000000), (781250000000000000000/3971896309413468805257), 2⟩],
   (199475000000/273999287133)⟩

theorem checked20 : input20.check 15 strip273Cell20 strip273Box2.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨5, (13/40), (137/420), (1/4), (2778994133/10000000000), (4539310067/2500000000), (781250000000000000000/3971896309413468805257), 2⟩],
   [⟨5, (13/40), (137/420), (1/2), (5255772871/10000000000), (4539310067/2500000000), (1328125000000000000000/3971896309413468805257), 3⟩],
   (997375000000/821997861399)⟩

theorem checked21 : input21.check 15 strip273Cell21 strip273Box2.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(5/8),
   [1],
   [⟨6, (13/40), (137/420), (-1/2), (-1723187759/5000000000), (4539310067/2500000000), (1328125000000000000000/3971896309413468805257), 3⟩],
   [⟨6, (13/40), (137/420), 0, (22538887/100000000), (4539310067/2500000000), (2421875000000000000000/3971896309413468805257), 4⟩],
   (157093246409416253/128437165843593750)⟩

theorem checked22 : input22.check 15 strip273Cell22 strip273Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip273Box2.domain 15)
  | 20 => some ⟨strip273Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip273Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip273Cell22, input22.certify checked22⟩
  | _ => none

theorem covers2 : strip273Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip273
