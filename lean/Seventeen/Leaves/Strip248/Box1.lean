module

public import Seventeen.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip248

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (31/105), (83/280), (-1/2), (-956433967/2000000000), (18829491361/10000000000), (-4718750000000000000000/16475804939586688898433), 2⟩],
   [⟨5, (31/105), (83/280), 0, (45523737/2000000000), (18829491361/10000000000), (-31250000000000000000/1497800449053335354403), 2⟩],
   (-45997780853564048950642616571528407/1269569820051570583800000000000000000)⟩

theorem checked2 : input2.check 17 strip248Cell2 strip248Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (31/105), (83/280), 0, (45523737/2000000000), (18829491361/10000000000), (-31250000000000000000/1497800449053335354403), 2⟩],
   [⟨5, (31/105), (83/280), (1/4), (2764627369/10000000000), (18829491361/10000000000), (7375000000000000000000/65903219772793609161991), 2⟩],
   (3738625283407195629/10801625246464000000)⟩

theorem checked3 : input3.check 17 strip248Cell3 strip248Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip248Box1.domain 17)
  | 2 => some ⟨strip248Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip248Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip248Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip248
