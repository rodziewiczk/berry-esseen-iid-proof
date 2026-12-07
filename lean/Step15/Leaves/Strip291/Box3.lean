module

public import Step15.CountPlacement.Strip291

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip291

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (97/280), (583/1680), 0, 0, (4609076831/2500000000), (-14375000000000000000000/129054151238319884365369), 2⟩, ⟨5, (583/1680), (73/210), 0, 0, (3688739991/2000000000), (-15000000000000000000000/129105899679272061113099), 2⟩],
   [⟨5, (97/280), (73/210), (1/2), (1004344229/2000000000), (3688739991/2000000000), (156250000000000000000/1008639841456377183879), 2⟩],
   (474750500000/844648868421)⟩

theorem checked16 : input16.check 15 strip291Cell16 strip291Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨6, (97/280), (73/210), (-1/2), (-863123749/2000000000), (3688739991/2000000000), (156250000000000000000/1008639841456377183879), 2⟩],
   [⟨6, (97/280), (73/210), 0, (293000279/2500000000), (3688739991/2000000000), (429687500000000000000/1008639841456377183879), 3⟩],
   (53589155128098035411/52790554276312500000)⟩

theorem checked17 : input17.check 15 strip291Cell17 strip291Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip291Box3.domain 15)
  | 16 => some ⟨strip291Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip291Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip291Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip291
