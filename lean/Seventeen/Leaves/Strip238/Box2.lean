module

public import Seventeen.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip238

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (17/60), (239/840), (-1/2), (-2335437613/5000000000), (3720586079/2000000000), (-1415000000000000000000/7813230764411696234919), 2⟩],
   [⟨5, (17/60), (239/840), 0, (95419051/2000000000), (3720586079/2000000000), (17125000000000000000000/195330769153632389612139), 2⟩],
   (16665000000/41696319679)⟩

theorem checked7 : input7.check 17 strip238Cell7 strip238Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (17/60), (239/840), 0, (95419051/2000000000), (3720586079/2000000000), (17125000000000000000000/195330769153632389612139), 2⟩],
   [⟨5, (17/60), (239/840), (1/2), (5501263253/10000000000), (3720586079/2000000000), (69625000000000000000000/195330769153632389612139), 3⟩],
   (10246744542516237/7445771371250000)⟩

theorem checked8 : input8.check 17 strip238Cell8 strip238Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip238Box2.domain 17)
  | 7 => some ⟨strip238Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip238Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip238Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip238
