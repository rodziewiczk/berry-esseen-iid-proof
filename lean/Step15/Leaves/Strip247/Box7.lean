module

public import Step15.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip247

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input54 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (247/840), (31/105), (-1/2), (-4307032319/10000000000), (1766660249/1000000000), (156250000000000000000/3864569295092684491467), 2⟩],
   [⟨5, (247/840), (31/105), (-1/4), (-1544819963/10000000000), (1766660249/1000000000), (78125000000000000000/429396588343631610163), 2⟩],
   (2513385000000/3512324093759)⟩

theorem checked54 : input54.check 15 strip247Cell54 strip247Box7.domain := by decide +kernel

def input55 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (247/840), (31/105), (-1/4), (-1544819963/10000000000), (1766660249/1000000000), (78125000000000000000/429396588343631610163), 2⟩],
   [⟨5, (247/840), (31/105), 0, (571745299/5000000000), (1766660249/1000000000), (1250000000000000000000/3864569295092684491467), 3⟩],
   (82941705000000/66734157781421)⟩

theorem checked55 : input55.check 15 strip247Cell55 strip247Box7.domain := by decide +kernel

def input56 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (247/840), (31/105), 0, (571745299/5000000000), (1766660249/1000000000), (1250000000000000000000/3864569295092684491467), 3⟩],
   [⟨5, (247/840), (31/105), (1/2), (1221438359/2000000000), (1766660249/1000000000), (781250000000000000000/1288189765030894830489), 4⟩],
   (653741962620634712979/417088486133881250000)⟩

theorem checked56 : input56.check 15 strip247Cell56 strip247Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip247Box7.domain 15)
  | 54 => some ⟨strip247Cell54, input54.certify checked54⟩
  | 55 => some ⟨strip247Cell55, input55.certify checked55⟩
  | 56 => some ⟨strip247Cell56, input56.certify checked56⟩
  | _ => none

theorem covers7 : strip247Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip247
