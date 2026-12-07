module

public import Step15.CountPlacement.Strip274

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip274

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (137/420), (55/168), 0, (212472103/10000000000), (1817426743/1000000000), (195312500000000000000/3975621000826518224559), 2⟩],
   [⟨5, (137/420), (55/168), (1/4), (1378252971/5000000000), (1817426743/1000000000), (39062500000000000000/209243210569816748661), 2⟩],
   (20944875000000/30294233131223)⟩

theorem checked14 : input14.check 15 strip274Cell14 strip274Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨5, (137/420), (55/168), (1/4), (1378252971/5000000000), (1817426743/1000000000), (39062500000000000000/209243210569816748661), 2⟩],
   [⟨5, (137/420), (55/168), (1/2), (2618070763/5000000000), (1817426743/1000000000), (429687500000000000000/1325207000275506074853), 3⟩],
   (35606287500000/30294233131223)⟩

theorem checked15 : input15.check 15 strip274Cell15 strip274Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (137/420), (55/168), (-1/2), (-3506791977/10000000000), (1817426743/1000000000), (429687500000000000000/1325207000275506074853), 3⟩],
   [⟨6, (137/420), (55/168), 0, (2181481497/10000000000), (1817426743/1000000000), (2382812500000000000000/3975621000826518224559), 4⟩],
   (729937567142364404901/605884662624460000000)⟩

theorem checked16 : input16.check 15 strip274Cell16 strip274Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip274Box2.domain 15)
  | 14 => some ⟨strip274Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip274Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip274Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip274Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip274
