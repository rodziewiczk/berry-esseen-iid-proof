module

public import Seventeen.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip248

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (31/105), (83/280), 0, (45523737/2000000000), (18829491361/10000000000), (-31250000000000000000/1497800449053335354403), 2⟩],
   [⟨5, (31/105), (83/280), (1/2), (2632137331/5000000000), (18829491361/10000000000), (16125000000000000000000/65903219772793609161991), 3⟩],
   (1322145234375/1308009307189)⟩

theorem checked4 : input4.check 17 strip248Cell4 strip248Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (31/105), (83/280), (-1/2), (-929208367/2500000000), (18829491361/10000000000), (16125000000000000000000/65903219772793609161991), 3⟩],
   [⟨6, (31/105), (83/280), 0, (59625947/312500000), (18829491361/10000000000), (33625000000000000000000/65903219772793609161991), 4⟩],
   (523981713929687938701/418562978300480000000)⟩

theorem checked5 : input5.check 17 strip248Cell5 strip248Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip248Box2.domain 17)
  | 4 => some ⟨strip248Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip248Cell5, input5.certify checked5⟩
  | _ => none

theorem covers2 : strip248Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip248
