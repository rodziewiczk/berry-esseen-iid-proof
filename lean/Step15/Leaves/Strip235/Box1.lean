module

public import Step15.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip235

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (47/168), (59/210), (-3/4), (-3436650041/5000000000), (17407676781/10000000000), (-67500000000000000000000/121853737441729417215833), 3⟩],
   [⟨4, (47/168), (59/210), (-1/2), (-4617252273/10000000000), (17407676781/10000000000), (-50000000000000000000000/121853737441729417215833), 3⟩],
   (-87187192087550336784012953125032941169/70349314641109792887500000000000000000)⟩

theorem checked4 : input4.check 15 strip235Cell4 strip235Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (47/168), (59/210), (-1/2), (-4617252273/10000000000), (17407676781/10000000000), (-50000000000000000000000/121853737441729417215833), 3⟩],
   [⟨4, (47/168), (59/210), (-3/8), (-171770611/500000000), (17407676781/10000000000), (-41250000000000000000000/121853737441729417215833), 3⟩],
   (-5842351631250000000/5627945171288783431)⟩

theorem checked5 : input5.check 15 strip235Cell5 strip235Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (47/168), (59/210), (-3/8), (-171770611/500000000), (17407676781/10000000000), (-41250000000000000000000/121853737441729417215833), 3⟩],
   [⟨4, (47/168), (59/210), (-1/4), (-2224504297/10000000000), (17407676781/10000000000), (-32500000000000000000000/121853737441729417215833), 2⟩],
   (-38832367675781250/46511943564370111)⟩

theorem checked6 : input6.check 15 strip235Cell6 strip235Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (47/168), (59/210), (-1/4), (-2224504297/10000000000), (17407676781/10000000000), (-32500000000000000000000/121853737441729417215833), 2⟩],
   [⟨4, (47/168), (59/210), 0, (65298279/2500000000), (17407676781/10000000000), (-15000000000000000000000/121853737441729417215833), 2⟩],
   (-308025597636641705420313/450235613703102674480000)⟩

theorem checked7 : input7.check 15 strip235Cell7 strip235Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip235Box1.domain 15)
  | 4 => some ⟨strip235Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip235Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip235Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip235Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip235Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip235
