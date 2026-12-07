module

public import Step15.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip229

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (229/840), (23/84), (-3/4), (-324365317/500000000), (17270112991/10000000000), (312500000000000000000/3777837217557677998983), 2⟩],
   [⟨5, (229/840), (23/84), (-1/2), (-3446380793/10000000000), (17270112991/10000000000), (859375000000000000000/3777837217557677998983), 3⟩],
   (12043303125000/12980592472367)⟩

theorem checked15 : input15.check 15 strip229Cell15 strip229Box4.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (229/840), (23/84), (-1/2), (-3446380793/10000000000), (17270112991/10000000000), (859375000000000000000/3777837217557677998983), 3⟩],
   [⟨5, (229/840), (23/84), 0, (284047191/1250000000), (17270112991/10000000000), (1953125000000000000000/3777837217557677998983), 4⟩],
   (42436795184909904303/25961184944734000000)⟩

theorem checked16 : input16.check 15 strip229Cell16 strip229Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip229Box4.domain 15)
  | 15 => some ⟨strip229Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip229Cell16, input16.certify checked16⟩
  | _ => none

theorem covers4 : strip229Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip229
