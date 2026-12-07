module

public import Eighteen.CountPlacement.Strip403

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip403

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨8, (403/840), (269/560), 0, 0, (662400851/312500000), (-45250000000000000000000/148377790600361162314803), 2⟩, ⟨8, (269/560), (101/210), 0, 0, (21197805047/10000000000), (-11500000000000000000000/37096158824812684738953), 2⟩],
   [⟨8, (403/840), (101/210), (1/2), (204854183/400000000), (21197805047/10000000000), (-2750000000000000000000/37096158824812684738953), 2⟩],
   (-51308474892956096578114709165468697/239246710714695827000000000000000000)⟩

theorem checked0 : input0.check 18 strip403Cell0 strip403Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨9, (403/840), (101/210), (-1/2), (-5001913761/10000000000), (21197805047/10000000000), (-2750000000000000000000/37096158824812684738953), 2⟩],
   [⟨9, (403/840), (101/210), 0, (13005327/1000000000), (21197805047/10000000000), (20000000000000000000/123653862774153498633), 2⟩],
   (770522442886879011/1781039246954000000)⟩

theorem checked1 : input1.check 18 strip403Cell1 strip403Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip403Box0.domain 18)
  | 0 => some ⟨strip403Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip403Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip403Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip403
