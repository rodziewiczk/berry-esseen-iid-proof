module

public import Step15.CountPlacement.Strip292

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip292

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (73/210), (293/840), (-1/2), (-4943788591/10000000000), (18458389959/10000000000), (-51250000000000000000000/129208729687665964610057), 3⟩],
   [⟨5, (73/210), (39/112), 0, 0, (18451060821/10000000000), (-7812500000000000000000/64578712864823757654341), 2⟩, ⟨5, (39/112), (293/840), 0, 0, (18458389959/10000000000), (-16250000000000000000000/129208729687665964610057), 2⟩],
   (-527430638505674999820338758626748479477/1451779328721103797334000000000000000000)⟩

theorem checked14 : input14.check 15 strip292Cell14 strip292Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (73/210), (39/112), 0, 0, (18451060821/10000000000), (-7812500000000000000000/64578712864823757654341), 2⟩, ⟨5, (39/112), (293/840), 0, 0, (18458389959/10000000000), (-16250000000000000000000/129208729687665964610057), 2⟩],
   [⟨5, (73/210), (293/840), (1/4), (1243479753/5000000000), (18458389959/10000000000), (19531250000000000000/2018886401793909524751), 2⟩],
   (3141731250000/47626190652851)⟩

theorem checked15 : input15.check 15 strip292Cell15 strip292Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨5, (73/210), (293/840), (1/4), (1243479753/5000000000), (18458389959/10000000000), (19531250000000000000/2018886401793909524751), 2⟩],
   [⟨5, (73/210), (293/840), (1/2), (626988393/1250000000), (18458389959/10000000000), (97656250000000000000/672962133931303174917), 2⟩],
   (343137872762139587139/952523813057020000000)⟩

theorem checked16 : input16.check 15 strip292Cell16 strip292Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip292Box3.domain 15)
  | 14 => some ⟨strip292Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip292Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip292Cell16, input16.certify checked16⟩
  | _ => none

theorem covers3 : strip292Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip292
