module

public import Eighteen.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip236

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (59/210), (79/280), (-1/2), (-4715739191/10000000000), (19093686851/10000000000), (-4500000000000000000000/14850645325040768410013), 2⟩],
   [⟨5, (59/210), (79/280), 0, (33605237/1250000000), (19093686851/10000000000), (-500000000000000000000/12150527993215174153647), 2⟩],
   (-573252280197409263852810646449672033/4998326389342618164531250000000000000)⟩

theorem checked14 : input14.check 18 strip236Cell14 strip236Box1.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (59/210), (79/280), 0, (33605237/1250000000), (19093686851/10000000000), (-500000000000000000000/12150527993215174153647), 2⟩],
   [⟨5, (59/210), (79/280), (1/4), (175113011/625000000), (19093686851/10000000000), (3000000000000000000/33413951988774225869), 2⟩],
   (9327793053363579837/28601980611895000000)⟩

theorem checked15 : input15.check 18 strip236Cell15 strip236Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip236Box1.domain 18)
  | 14 => some ⟨strip236Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip236Cell15, input15.certify checked15⟩
  | _ => none

theorem covers1 : strip236Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip236
