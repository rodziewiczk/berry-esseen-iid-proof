module

public import Step16.CountPlacement.Strip299

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip299

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (299/840), (5/14), (-1/2), (-4935991279/10000000000), (383325939/200000000), (-3750000000/33541019659), 2⟩],
   [⟨6, (299/840), (5/14), 0, (251402753/10000000000), (383325939/200000000), (10000000000000000000000/67082039332016770509833), 2⟩],
   (428951040000000/774503516611513)⟩

theorem checked6 : input6.check 16 strip299Cell6 strip299Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (299/840), (5/14), 0, (251402753/10000000000), (383325939/200000000), (10000000000000000000000/67082039332016770509833), 2⟩],
   [⟨6, (299/840), (5/14), (1/2), (5234765423/10000000000), (383325939/200000000), (2500000000000000000000/6098367212001524591803), 3⟩],
   (8868212394472589697/9681293957643912500)⟩

theorem checked7 : input7.check 16 strip299Cell7 strip299Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip299Box2.domain 16)
  | 6 => some ⟨strip299Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip299Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip299Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip299
