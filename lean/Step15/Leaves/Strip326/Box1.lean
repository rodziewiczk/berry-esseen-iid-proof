module

public import Step15.CountPlacement.Strip326

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip326

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(17/16),
   [(-1/4), (5273/4096)],
   [⟨5, (163/420), (109/280), 0, (1994053/250000000), (4721053381/2500000000), (-11750000000000000000000/26437898930099172129257), 3⟩],
   [⟨5, (163/420), (109/280), (1/2), (2618439933/5000000000), (4721053381/2500000000), (-4750000000000000000000/26437898930099172129257), 2⟩],
   (-38698796317711486664687577710777220339/74406407452202086155850000000000000000)⟩

theorem checked1 : input1.check 15 strip326Cell1 strip326Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (163/420), (109/280), (-1/2), (-5045847391/10000000000), (4721053381/2500000000), (-4750000000000000000000/26437898930099172129257), 2⟩],
   [⟨6, (163/420), (109/280), 0, (3453153/500000000), (4721053381/2500000000), (19531250000000000000/229495650482015408421), 2⟩],
   (31417312500000/102070867411769)⟩

theorem checked2 : input2.check 15 strip326Cell2 strip326Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (163/420), (109/280), 0, (3453153/500000000), (4721053381/2500000000), (19531250000000000000/229495650482015408421), 2⟩],
   [⟨6, (163/420), (109/280), (1/2), (5066470913/10000000000), (4721053381/2500000000), (722656250000000000000/2065460854338138675789), 3⟩],
   (142294188813280827183/408283469647076000000)⟩

theorem checked3 : input3.check 15 strip326Cell3 strip326Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip326Box1.domain 15)
  | 1 => some ⟨strip326Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip326Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip326Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip326Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip326
