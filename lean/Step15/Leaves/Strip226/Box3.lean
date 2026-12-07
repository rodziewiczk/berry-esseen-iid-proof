module

public import Step15.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip226

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input40 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨4, (113/420), (227/840), (-1/2), (-4579721421/10000000000), (4299812501/2500000000), (-7750000000000000000000/24078950002796005060499), 2⟩],
   [⟨4, (113/420), (227/840), (-1/4), (-2111482273/10000000000), (4299812501/2500000000), (-4250000000000000000000/24078950002796005060499), 2⟩],
   (-55435610673120020119445520131470659/97012440053827958825781250000000000)⟩

theorem checked40 : input40.check 15 strip226Cell40 strip226Box3.domain := by decide +kernel

def input41 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (113/420), (227/840), (-1/4), (-2111482273/10000000000), (4299812501/2500000000), (-4250000000000000000000/24078950002796005060499), 2⟩],
   [⟨4, (113/420), (227/840), 0, (8413449/200000000), (4299812501/2500000000), (-750000000000000000000/24078950002796005060499), 2⟩],
   (-8940390327421875000/124175923268899787297)⟩

theorem checked41 : input41.check 15 strip226Cell41 strip226Box3.domain := by decide +kernel

def input42 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (113/420), (227/840), 0, (8413449/200000000), (4299812501/2500000000), (-750000000000000000000/24078950002796005060499), 2⟩],
   [⟨4, (113/420), (227/840), (1/8), (169411673/1000000000), (4299812501/2500000000), (19531250000000000000/470291992348132791081), 2⟩],
   (10472437500000/51280787197153)⟩

theorem checked42 : input42.check 15 strip226Cell42 strip226Box3.domain := by decide +kernel

def input43 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (113/420), (227/840), (1/8), (169411673/1000000000), (4299812501/2500000000), (19531250000000000000/470291992348132791081), 2⟩],
   [⟨4, (113/420), (227/840), (3/16), (2329818833/10000000000), (4299812501/2500000000), (12207031250000000000/156763997449377597027), 2⟩],
   (17803143750000/51280787197153)⟩

theorem checked43 : input43.check 15 strip226Cell43 strip226Box3.domain := by decide +kernel

def input44 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (113/420), (227/840), (-13/16), (-1780717637/2500000000), (4299812501/2500000000), (12207031250000000000/156763997449377597027), 2⟩],
   [⟨5, (113/420), (227/840), (-3/4), (-3170025081/5000000000), (4299812501/2500000000), (53710937500000000000/470291992348132791081), 2⟩],
   (1018743124192893351/2564039359857650000)⟩

theorem checked44 : input44.check 15 strip226Cell44 strip226Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip226Box3.domain 15)
  | 40 => some ⟨strip226Cell40, input40.certify checked40⟩
  | 41 => some ⟨strip226Cell41, input41.certify checked41⟩
  | 42 => some ⟨strip226Cell42, input42.certify checked42⟩
  | 43 => some ⟨strip226Cell43, input43.certify checked43⟩
  | 44 => some ⟨strip226Cell44, input44.certify checked44⟩
  | _ => none

theorem covers3 : strip226Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip226
