module

public import Seventeen.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip244

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (61/210), (7/24), (-1/2), (-4748646581/10000000000), (9370369227/5000000000), (-625000000000000000000/2555555243398890589437), 2⟩],
   [⟨5, (61/210), (7/24), (-1/4), (-1117873213/5000000000), (9370369227/5000000000), (-3125000000000000000000/28111107677387796483807), 2⟩],
   (-14697650376890720260597559541696256701/40633964076696734292500000000000000000)⟩

theorem checked4 : input4.check 17 strip244Cell4 strip244Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (61/210), (7/24), (-1/4), (-1117873213/5000000000), (9370369227/5000000000), (-3125000000000000000000/28111107677387796483807), 2⟩],
   [⟨5, (61/210), (7/24), 0, (314546317/10000000000), (9370369227/5000000000), (125000000000000000000/5622221536715854573461), 2⟩],
   (5445667500000/41262435677543)⟩

theorem checked5 : input5.check 17 strip244Cell5 strip244Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (61/210), (7/24), 0, (314546317/10000000000), (9370369227/5000000000), (125000000000000000000/5622221536715854573461), 2⟩],
   [⟨5, (61/210), (7/24), (1/4), (2856631609/10000000000), (9370369227/5000000000), (125000000000000000000/803174505245122081923), 2⟩],
   (7205782243373987301/20631217838771500000)⟩

theorem checked6 : input6.check 17 strip244Cell6 strip244Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip244Box1.domain 17)
  | 4 => some ⟨strip244Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip244Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip244Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip244Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip244
