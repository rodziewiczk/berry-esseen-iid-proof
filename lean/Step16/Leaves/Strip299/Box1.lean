module

public import Step16.CountPlacement.Strip299

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip299

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (299/840), (5/14), (-3/4), (-936935387/1250000000), (383325939/200000000), (-8125000000/33541019659), 2⟩],
   [⟨6, (299/840), (5/14), (-1/2), (-4935991279/10000000000), (383325939/200000000), (-3750000000/33541019659), 2⟩],
   (-5917059146553793510318517148486677897/18110315589411361014003906250000000000)⟩

theorem checked4 : input4.check 16 strip299Cell4 strip299Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (299/840), (5/14), (-1/2), (-4935991279/10000000000), (383325939/200000000), (-3750000000/33541019659), 2⟩],
   [⟨6, (299/840), (5/14), 0, (251402753/10000000000), (383325939/200000000), (10000000000000000000000/67082039332016770509833), 2⟩],
   (40161220558048559781/121016174470548906250)⟩

theorem checked5 : input5.check 16 strip299Cell5 strip299Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip299Box1.domain 16)
  | 4 => some ⟨strip299Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip299Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip299Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip299
