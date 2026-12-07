module

public import Step16.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip224

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (4/15), (15/56), (-3/4), (-6737343633/10000000000), (17713709669/10000000000), (-18125000000/30998991919), 3⟩],
   [⟨4, (4/15), (15/56), (-1/2), (-4518928623/10000000000), (17713709669/10000000000), (-13750000000/30998991919), 3⟩],
   (-863509247392229932640440970026603/603772908434826240000000000000000)⟩

theorem checked2 : input2.check 16 strip224Cell2 strip224Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (4/15), (15/56), (-1/2), (-4518928623/10000000000), (17713709669/10000000000), (-13750000000/30998991919), 3⟩],
   [⟨4, (4/15), (15/56), (-3/8), (-670743579/2000000000), (17713709669/10000000000), (-11562500000/30998991919), 3⟩],
   (-411123773046875/343052788883424)⟩

theorem checked3 : input3.check 16 strip224Cell3 strip224Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), (-3/8), (-670743579/2000000000), (17713709669/10000000000), (-11562500000/30998991919), 3⟩],
   [⟨4, (4/15), (15/56), (-1/4), (-13484021/62500000), (17713709669/10000000000), (-9375000000/30998991919), 2⟩],
   (-330713346131640625/332075099639154432)⟩

theorem checked4 : input4.check 16 strip224Cell4 strip224Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), (-1/4), (-13484021/62500000), (17713709669/10000000000), (-9375000000/30998991919), 2⟩],
   [⟨4, (4/15), (15/56), 0, (306329839/10000000000), (17713709669/10000000000), (-5000000000/30998991919), 2⟩],
   (-1251472297162825165335271/1771067198075490304000000)⟩

theorem checked5 : input5.check 16 strip224Cell5 strip224Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip224Box1.domain 16)
  | 2 => some ⟨strip224Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip224Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip224Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip224Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip224Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip224
