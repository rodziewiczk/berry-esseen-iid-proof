module

public import Step16.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip225

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (113/420), (-1/2), (-4516406127/10000000000), (8869295299/5000000000), (-42250000000/93127600629), 3⟩],
   [⟨4, (15/56), (113/420), 0, (11822067/400000000), (8869295299/5000000000), (-16000000000/93127600629), 2⟩],
   (-126046636711301540061615018665786181417/211210276302661762625000000000000000000)⟩

theorem checked6 : input6.check 16 strip225Cell6 strip225Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (113/420), 0, (11822067/400000000), (8869295299/5000000000), (-16000000000/93127600629), 2⟩],
   [⟨4, (15/56), (113/420), (1/4), (2810395591/10000000000), (8869295299/5000000000), (-2875000000/93127600629), 2⟩],
   (-126901351220000000/1689682210421294101)⟩

theorem checked7 : input7.check 16 strip225Cell7 strip225Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨4, (15/56), (113/420), (1/4), (2810395591/10000000000), (8869295299/5000000000), (-2875000000/93127600629), 2⟩],
   [⟨4, (15/56), (113/420), (1/2), (213447481/400000000), (8869295299/5000000000), (820000000000000000000/7450208052001862552013), 2⟩],
   (59860124148181229537/170217678840937500000)⟩

theorem checked8 : input8.check 16 strip225Cell8 strip225Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip225Box2.domain 16)
  | 6 => some ⟨strip225Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip225Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip225Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip225Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip225
