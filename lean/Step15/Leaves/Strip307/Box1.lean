module

public import Step15.CountPlacement.Strip307

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip307

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (307/840), (41/112), 0, 0, (9328648169/5000000000), (-85937500000000000000/326502685904433970617), 2⟩, ⟨5, (41/112), (11/30), 0, 0, (18663690239/10000000000), (-2500000000000000000000/9331845118928256668143), 2⟩],
   [⟨5, (307/840), (11/30), (1/8), (585761499/5000000000), (18663690239/10000000000), (-1875000000000000000000/9331845118928256668143), 2⟩],
   (-11240275927720163223111982077948443199/19101676568011148366368750000000000000)⟩

theorem checked2 : input2.check 15 strip307Cell2 strip307Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (307/840), (41/112), (1/8), (1265895139/10000000000), (9328648169/5000000000), (-64062500000000000000/326502685904433970617), 2⟩],
   [⟨5, (307/840), (41/112), (3/16), (190063883/1000000000), (9328648169/5000000000), (-53125000000000000000/326502685904433970617), 2⟩],
   (-19323575215312500000/39717038195864282903)⟩

theorem checked3 : input3.check 15 strip307Cell3 strip307Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (41/112), (11/30), (1/8), (633449037/5000000000), (18663690239/10000000000), (-1875000000000000000000/9331845118928256668143), 2⟩],
   [⟨5, (41/112), (11/30), (3/16), (1901671851/10000000000), (18663690239/10000000000), (-1562500000000000000000/9331845118928256668143), 2⟩],
   (-27201885969375000000/54371096420096879339)⟩

theorem checked4 : input4.check 15 strip307Cell4 strip307Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(31/32),
   [(-1/4), (2717/2048)],
   [⟨5, (307/840), (11/30), (3/16), (225688089/1250000000), (18663690239/10000000000), (-1562500000000000000000/9331845118928256668143), 2⟩],
   [⟨5, (307/840), (11/30), (1/4), (2443050853/10000000000), (18663690239/10000000000), (-1250000000000000000000/9331845118928256668143), 2⟩],
   (-90509956632421875000/235097557760137210663)⟩

theorem checked5 : input5.check 15 strip307Cell5 strip307Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(31/32),
   [0],
   [⟨5, (307/840), (11/30), (1/4), (2443050853/10000000000), (18663690239/10000000000), (-1250000000000000000000/9331845118928256668143), 2⟩],
   [⟨5, (307/840), (11/30), (1/2), (78355951/156250000), (18663690239/10000000000), 0, 2⟩],
   (12566925000000/393993534453259)⟩

theorem checked6 : input6.check 15 strip307Cell6 strip307Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨6, (307/840), (11/30), (-1/2), (-477613381/1000000000), (18663690239/10000000000), 0, 2⟩],
   [⟨6, (307/840), (11/30), 0, (532815599/10000000000), (18663690239/10000000000), (156250000000000000000/583240320054197363331), 3⟩],
   (349443539603764822629/984983836133147500000)⟩

theorem checked7 : input7.check 15 strip307Cell7 strip307Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip307Box1.domain 15)
  | 2 => some ⟨strip307Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip307Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip307Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip307Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip307Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip307Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip307Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip307
