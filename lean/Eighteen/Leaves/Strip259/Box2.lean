module

public import Eighteen.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip259

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨6, (37/120), (13/42), (-1/2), (-2337522577/5000000000), (19613614597/10000000000), (-2500000000000000000000/68647651074061313799951), 2⟩],
   [⟨6, (37/120), (13/42), 0, (605500423/10000000000), (19613614597/10000000000), (75000000000000000000/343238255444633683057), 3⟩],
   (6462990000000/7091016287857)⟩

theorem checked17 : input17.check 18 strip259Cell17 strip259Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (37/120), (13/42), 0, (605500423/10000000000), (19613614597/10000000000), (75000000000000000000/343238255444633683057), 3⟩],
   [⟨6, (37/120), (13/42), (1/2), (5590628547/10000000000), (19613614597/10000000000), (162500000000000000000/343238255444633683057), 3⟩],
   (19429093688537442879/17727540719642500000)⟩

theorem checked18 : input18.check 18 strip259Cell18 strip259Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip259Box2.domain 18)
  | 17 => some ⟨strip259Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip259Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip259Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip259
