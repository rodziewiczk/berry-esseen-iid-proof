module

public import Step15.CountPlacement.Strip371

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip371

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨7, (53/120), (31/70), (-1/2), (-2492753093/5000000000), (1202377269/625000000), (-5000000000000000000000/67333127055745904654343), 2⟩],
   [⟨7, (53/120), (31/70), 0, (195811541/10000000000), (1202377269/625000000), (156250000000000000000/841664088366484146309), 2⟩],
   (13247359937131128831/22042191713172500000)⟩

theorem checked2 : input2.check 15 strip371Cell2 strip371Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨7, (3315524641947179/7500000000000000), (31/70), 0, (25353219/1000000000), (1202377269/625000000), (156250000000000000000/841664088366484146309), 2⟩],
   [⟨7, (3315524641947179/7500000000000000), (31/70), (1/2), (1295935081/2500000000), (1202377269/625000000), (125000000000000000000/280554696122161382103), 3⟩],
   (13799333267844925865625000000000000000000/22967165186244913245510461793055011736589)⟩

theorem checked3 : input3.check 15 strip371Cell3 strip371Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip371Box1.domain 15)
  | 2 => some ⟨strip371Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip371Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip371Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip371
