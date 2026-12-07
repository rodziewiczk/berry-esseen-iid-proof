module

public import Seventeen.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip247

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (247/840), (31/105), (-1/2), (-2387400707/5000000000), (3761506911/2000000000), (-27250000000000000000000/98739556398812181511659), 2⟩],
   [⟨5, (247/840), (31/105), 0, (247823091/10000000000), (3761506911/2000000000), (-1000000000000000000000/98739556398812181511659), 2⟩],
   (167559000000/66734157781421)⟩

theorem checked3 : input3.check 17 strip247Cell3 strip247Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (247/840), (31/105), 0, (247823091/10000000000), (3761506911/2000000000), (-1000000000000000000000/98739556398812181511659), 2⟩],
   [⟨5, (247/840), (31/105), (1/4), (696565647/2500000000), (3761506911/2000000000), (24250000000000000000000/197479112840964867812361), 2⟩],
   (7237606838841273699/20854424306694062500)⟩

theorem checked4 : input4.check 17 strip247Cell4 strip247Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip247Box1.domain 17)
  | 3 => some ⟨strip247Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip247Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip247Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip247
