module

public import Seventeen.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip226

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (113/420), (151/560), (-13/16), (-152071121/200000000), (365945623/200000000), (-750000000000000000000/3461647784213529609853), 2⟩],
   [⟨5, (113/420), (151/560), (-3/4), (-6945339731/10000000000), (365945623/200000000), (-2125000000000000000000/11643724365081872324051), 2⟩],
   (-13080012515723459430884904242712303103/19602533741947571253918750000000000000)⟩

theorem checked5 : input5.check 17 strip226Cell5 strip226Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (151/560), (227/840), (-13/16), (-3804945469/5000000000), (114437499/62500000), (-17075000000000000000000/76901999317431959123607), 2⟩],
   [⟨5, (151/560), (227/840), (-3/4), (-6953684567/10000000000), (114437499/62500000), (-14450000000000000000000/76901999317431959123607), 2⟩],
   (-3025782984357431628534412880066542016793/4405779587165957245775650000000000000000)⟩

theorem checked6 : input6.check 17 strip226Cell6 strip226Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (113/420), (227/840), (-3/4), (-7060369777/10000000000), (114437499/62500000), (-14450000000000000000000/76901999317431959123607), 2⟩],
   [⟨5, (113/420), (227/840), (-1/2), (-1099365059/2500000000), (114437499/62500000), (-3950000000000000000000/76901999317431959123607), 2⟩],
   (-7522587687391875000000/49495911416432980719637)⟩

theorem checked7 : input7.check 17 strip226Cell7 strip226Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (113/420), (227/840), (-1/2), (-1099365059/2500000000), (114437499/62500000), (-3950000000000000000000/76901999317431959123607), 2⟩],
   [⟨5, (113/420), (227/840), 0, (466238507/5000000000), (114437499/62500000), (171875000000000000000/775221767487577159533), 3⟩],
   (181844021059754629611/512807871971530000000)⟩

theorem checked8 : input8.check 17 strip226Cell8 strip226Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip226Box1.domain 17)
  | 5 => some ⟨strip226Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip226Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip226Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip226Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip226Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip226
