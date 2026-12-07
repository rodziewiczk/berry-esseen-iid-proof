module

public import Step16.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip256

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (32/105), (257/840), 0, (12431607/400000000), (460809637/250000000), (2200000000000000000000/38708009508009677002377), 2⟩],
   [⟨5, (32/105), (257/840), (1/4), (2856055911/10000000000), (460809637/250000000), (7450000000000000000000/38708009508009677002377), 3⟩],
   (685071953125/896063345696)⟩

theorem checked10 : input10.check 16 strip256Cell10 strip256Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨5, (32/105), (257/840), (1/4), (2856055911/10000000000), (460809637/250000000), (7450000000000000000000/38708009508009677002377), 3⟩],
   [⟨5, (32/105), (257/840), (1/2), (1333959469/2500000000), (460809637/250000000), (12700000000000000000000/38708009508009677002377), 3⟩],
   (571620546875/448031672848)⟩

theorem checked11 : input11.check 16 strip256Cell11 strip256Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (32/105), (257/840), (-1/2), (-671251943/2000000000), (460809637/250000000), (12700000000000000000000/38708009508009677002377), 3⟩],
   [⟨6, (32/105), (257/840), 0, (2356053201/10000000000), (460809637/250000000), (23200000000000000000000/38708009508009677002377), 4⟩],
   (93168122612858950839/71685067655680000000)⟩

theorem checked12 : input12.check 16 strip256Cell12 strip256Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip256Box2.domain 16)
  | 10 => some ⟨strip256Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip256Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip256Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip256Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip256
