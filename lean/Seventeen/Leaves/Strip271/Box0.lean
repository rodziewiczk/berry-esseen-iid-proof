module

public import Seventeen.CountPlacement.Strip271

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip271

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (271/840), (34/105), (-1/2), (-2363372887/5000000000), (9646589519/5000000000), (-52750000000000000000000/101289189929586331347213), 3⟩],
   [⟨5, (271/840), (34/105), 0, (19860133/10000000000), (9646589519/5000000000), (-26500000000000000000000/101289189929586331347213), 2⟩],
   (-224849502673666804300027469056954738879/270370105628163797309531250000000000000)⟩

theorem checked0 : input0.check 17 strip271Cell0 strip271Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (271/840), (34/105), 0, (19860133/10000000000), (9646589519/5000000000), (-26500000000000000000000/101289189929586331347213), 2⟩],
   [⟨5, (271/840), (34/105), (1/4), (2530271173/10000000000), (9646589519/5000000000), (-13375000000000000000000/101289189929586331347213), 2⟩],
   (-468068770720269794975949/744244591836665936680000)⟩

theorem checked1 : input1.check 17 strip271Cell1 strip271Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip271Box0.domain 17)
  | 0 => some ⟨strip271Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip271Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip271Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip271
