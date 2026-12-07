module

public import Step15.CountPlacement.Strip292

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip292

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (73/210), (39/112), 0, 0, (18451060821/10000000000), (-7812500000000000000000/64578712864823757654341), 2⟩, ⟨5, (39/112), (293/840), 0, 0, (18458389959/10000000000), (-16250000000000000000000/129208729687665964610057), 2⟩],
   [⟨5, (73/210), (293/840), (1/2), (626988393/1250000000), (18458389959/10000000000), (97656250000000000000/672962133931303174917), 2⟩],
   (25133850000000/47626190652851)⟩

theorem checked17 : input17.check 15 strip292Cell17 strip292Box4.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (73/210), (293/840), (-1/2), (-2175975567/5000000000), (18458389959/10000000000), (97656250000000000000/672962133931303174917), 2⟩],
   [⟨6, (73/210), (293/840), 0, (224830921/2000000000), (18458389959/10000000000), (839843750000000000000/2018886401793909524751), 3⟩],
   (1917749474864949443319/1905047626114040000000)⟩

theorem checked18 : input18.check 15 strip292Cell18 strip292Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip292Box4.domain 15)
  | 17 => some ⟨strip292Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip292Cell18, input18.certify checked18⟩
  | _ => none

theorem covers4 : strip292Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip292
