module

public import Step15.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip247

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (247/840), (31/105), 0, (161540511/10000000000), (1766660249/1000000000), (-7500000000000000000000/30916554353955772455863), 2⟩],
   [⟨4, (247/840), (31/105), (1/4), (166945027/625000000), (1766660249/1000000000), (-3125000000000000000000/30916554353955772455863), 2⟩],
   (-211021640826282685648650331093962138291/684042784038579961547500000000000000000)⟩

theorem checked20 : input20.check 15 strip247Cell20 strip247Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨4, (247/840), (31/105), (1/4), (166945027/625000000), (1766660249/1000000000), (-3125000000000000000000/30916554353955772455863), 2⟩],
   [⟨4, (247/840), (31/105), (1/2), (652099207/1250000000), (1766660249/1000000000), (156250000000000000000/3864569295092684491467), 2⟩],
   (12566925000000/66734157781421)⟩

theorem checked21 : input21.check 15 strip247Cell21 strip247Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (247/840), (31/105), (-1/2), (-4307032319/10000000000), (1766660249/1000000000), (156250000000000000000/3864569295092684491467), 2⟩],
   [⟨5, (247/840), (31/105), 0, (571745299/5000000000), (1766660249/1000000000), (1250000000000000000000/3864569295092684491467), 3⟩],
   (160518558806590844601/417088486133881250000)⟩

theorem checked22 : input22.check 15 strip247Cell22 strip247Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip247Box3.domain 15)
  | 20 => some ⟨strip247Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip247Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip247Cell22, input22.certify checked22⟩
  | _ => none

theorem covers3 : strip247Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip247
