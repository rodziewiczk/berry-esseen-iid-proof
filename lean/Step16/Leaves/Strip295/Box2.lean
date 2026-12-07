module

public import Step16.CountPlacement.Strip295

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip295

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (59/168), (37/105), (-1/2), (-487249271/1000000000), (2388559277/1250000000), (-7250000000/100319489613), 2⟩],
   [⟨6, (59/168), (37/105), 0, (359480233/10000000000), (2388559277/1250000000), (38000000000000000000000/200638979268050159744817), 2⟩],
   (1340472000000/1918617935363)⟩

theorem checked6 : input6.check 16 strip295Cell6 strip295Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (59/168), (37/105), 0, (359480233/10000000000), (2388559277/1250000000), (38000000000000000000000/200638979268050159744817), 2⟩],
   [⟨6, (59/168), (37/105), (1/2), (2665453701/5000000000), (2388559277/1250000000), (90500000000000000000000/200638979268050159744817), 3⟩],
   (452264659649244586431/479654483840750000000)⟩

theorem checked7 : input7.check 16 strip295Cell7 strip295Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip295Box2.domain 16)
  | 6 => some ⟨strip295Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip295Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip295Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip295
