module

public import Step15.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip235

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (47/168), (59/210), (-3/4), (-3436650041/5000000000), (17407676781/10000000000), (-67500000000000000000000/121853737441729417215833), 3⟩],
   [⟨4, (47/168), (59/210), (-1/2), (-4617252273/10000000000), (17407676781/10000000000), (-50000000000000000000000/121853737441729417215833), 3⟩],
   (-1561227958584071286982533185334812802927/1263739626795620202140000000000000000000)⟩

theorem checked0 : input0.check 15 strip235Cell0 strip235Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (47/168), (59/210), (-1/2), (-4617252273/10000000000), (17407676781/10000000000), (-50000000000000000000000/121853737441729417215833), 3⟩],
   [⟨4, (47/168), (59/210), (-3/8), (-171770611/500000000), (17407676781/10000000000), (-41250000000000000000000/121853737441729417215833), 3⟩],
   (-65434338270000000000/63186981339781010107)⟩

theorem checked1 : input1.check 15 strip235Cell1 strip235Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (47/168), (59/210), (-3/8), (-171770611/500000000), (17407676781/10000000000), (-41250000000000000000000/121853737441729417215833), 3⟩],
   [⟨4, (47/168), (59/210), (-1/4), (-2224504297/10000000000), (17407676781/10000000000), (-32500000000000000000000/121853737441729417215833), 2⟩],
   (-434922517968750000/522206457353562067)⟩

theorem checked2 : input2.check 15 strip235Cell2 strip235Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (47/168), (59/210), (-1/4), (-2224504297/10000000000), (17407676781/10000000000), (-32500000000000000000000/121853737441729417215833), 2⟩],
   [⟨4, (47/168), (59/210), 0, (65298279/2500000000), (17407676781/10000000000), (-15000000000000000000000/121853737441729417215833), 2⟩],
   (-2156179183456491937942191/3159349066989050505350000)⟩

theorem checked3 : input3.check 15 strip235Cell3 strip235Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip235Box0.domain 15)
  | 0 => some ⟨strip235Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip235Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip235Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip235Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip235Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip235
