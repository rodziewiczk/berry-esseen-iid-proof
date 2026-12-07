module

public import Step15.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip244

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input52 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (61/210), (7/24), (-3/4), (-7014772617/10000000000), (17603858479/10000000000), (-625000000000000000000/8801929238445700731899), 2⟩],
   [⟨5, (61/210), (7/24), (-1/2), (-2097871611/5000000000), (17603858479/10000000000), (7812500000000000000/110024115504805813167), 2⟩],
   (12566925000000/41262435677543)⟩

theorem checked52 : input52.check 15 strip244Cell52 strip244Box9.domain := by decide +kernel

def input53 : CountLeafInput :=
  ⟨(11/16),
   [(7/4)],
   [⟨5, (61/210), (7/24), (-1/2), (-2097871611/5000000000), (17603858479/10000000000), (7812500000000000000/110024115504805813167), 2⟩],
   [⟨5, (61/210), (7/24), 0, (324514961/2500000000), (17603858479/10000000000), (39062500000000000000/110024115504805813167), 3⟩],
   (158958413748187541271/412624356775430000000)⟩

theorem checked53 : input53.check 15 strip244Cell53 strip244Box9.domain := by decide +kernel

def lookup9 : ℕ → Option (CertifiedRectangle strip244Box9.domain 15)
  | 52 => some ⟨strip244Cell52, input52.certify checked52⟩
  | 53 => some ⟨strip244Cell53, input53.certify checked53⟩
  | _ => none

theorem covers9 : strip244Box9.checkLeaves lookup9 := by decide +kernel

end Sharp.Step15.Leaves.Strip244
