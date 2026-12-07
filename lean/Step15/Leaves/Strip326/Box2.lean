module

public import Step15.CountPlacement.Strip326

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip326

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨5, (163/420), (109/280), (1/4), (1302572277/5000000000), (4721053381/2500000000), (-8250000000000000000000/26437898930099172129257), 2⟩],
   [⟨5, (163/420), (109/280), (1/2), (2618439933/5000000000), (4721053381/2500000000), (-4750000000000000000000/26437898930099172129257), 2⟩],
   (-2238814343021062859027931987142033713/4405955998432883006312500000000000000)⟩

theorem checked4 : input4.check 15 strip326Cell4 strip326Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨6, (163/420), (109/280), (-1/2), (-5045847391/10000000000), (4721053381/2500000000), (-4750000000000000000000/26437898930099172129257), 2⟩],
   [⟨6, (163/420), (109/280), 0, (3453153/500000000), (4721053381/2500000000), (19531250000000000000/229495650482015408421), 2⟩],
   (31417312500000/102070867411769)⟩

theorem checked5 : input5.check 15 strip326Cell5 strip326Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (163/420), (109/280), 0, (3453153/500000000), (4721053381/2500000000), (19531250000000000000/229495650482015408421), 2⟩],
   [⟨6, (163/420), (109/280), (1/2), (5066470913/10000000000), (4721053381/2500000000), (722656250000000000000/2065460854338138675789), 3⟩],
   (179234536216407098301/510354337058845000000)⟩

theorem checked6 : input6.check 15 strip326Cell6 strip326Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip326Box2.domain 15)
  | 4 => some ⟨strip326Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip326Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip326Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip326Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip326
