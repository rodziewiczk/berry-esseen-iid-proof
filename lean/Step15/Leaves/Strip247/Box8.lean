module

public import Step15.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip247

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input57 : CountLeafInput :=
  ⟨(45/64),
   [(7/4)],
   [⟨5, (247/840), (31/105), (-1/2), (-4307032319/10000000000), (1766660249/1000000000), (156250000000000000000/3864569295092684491467), 2⟩],
   [⟨5, (247/840), (31/105), 0, (571745299/5000000000), (1766660249/1000000000), (1250000000000000000000/3864569295092684491467), 3⟩],
   (82941705000000/66734157781421)⟩

theorem checked57 : input57.check 15 strip247Cell57 strip247Box8.domain := by decide +kernel

def input58 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (247/840), (31/105), 0, (571745299/5000000000), (1766660249/1000000000), (1250000000000000000000/3864569295092684491467), 3⟩],
   [⟨5, (247/840), (31/105), (1/2), (1221438359/2000000000), (1766660249/1000000000), (781250000000000000000/1288189765030894830489), 4⟩],
   (484900987326865220727/333670788907105000000)⟩

theorem checked58 : input58.check 15 strip247Cell58 strip247Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip247Box8.domain 15)
  | 57 => some ⟨strip247Cell57, input57.certify checked57⟩
  | 58 => some ⟨strip247Cell58, input58.certify checked58⟩
  | _ => none

theorem covers8 : strip247Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip247
