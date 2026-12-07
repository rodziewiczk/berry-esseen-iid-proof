module

public import Seventeen.CountPlacement.Strip265

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip265

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨6, (53/168), (19/60), (-1/2), (-896784669/2000000000), (1917970571/1000000000), (250000000000000000000/4109936938398396318693), 2⟩],
   [⟨6, (53/168), (19/60), 0, (911317259/10000000000), (1917970571/1000000000), (9250000000000000000000/28769558568788774230851), 3⟩],
   (7171525200000/5664756923141)⟩

theorem checked16 : input16.check 17 strip265Cell16 strip265Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨6, (53/168), (19/60), 0, (911317259/10000000000), (1917970571/1000000000), (9250000000000000000000/28769558568788774230851), 3⟩],
   [⟨6, (53/168), (19/60), (1/2), (2930454163/5000000000), (1917970571/1000000000), (16750000000000000000000/28769558568788774230851), 4⟩],
   (307526077123845497379/221279567310195312500)⟩

theorem checked17 : input17.check 17 strip265Cell17 strip265Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip265Box2.domain 17)
  | 16 => some ⟨strip265Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip265Cell17, input17.certify checked17⟩
  | _ => none

theorem covers2 : strip265Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip265
