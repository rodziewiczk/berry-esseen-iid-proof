module

public import Seventeen.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip226

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (113/420), (227/840), (-1/2), (-268380861/625000000), (114437499/62500000), (-45950000000000000000000/76901999317431959123607), 3⟩],
   [⟨4, (113/420), (227/840), 0, (329273107/10000000000), (114437499/62500000), (-24950000000000000000000/76901999317431959123607), 2⟩],
   (-16919933590933524444294477412312702349457/15446981776097928843574062500000000000000)⟩

theorem checked0 : input0.check 17 strip226Cell0 strip226Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (113/420), (227/840), 0, (329273107/10000000000), (114437499/62500000), (-24950000000000000000000/76901999317431959123607), 2⟩],
   [⟨4, (113/420), (227/840), (1/8), (39009969/250000000), (114437499/62500000), (-19700000000000000000000/76901999317431959123607), 2⟩],
   (-44108894695064062500000/49430341683513372299437)⟩

theorem checked1 : input1.check 17 strip226Cell1 strip226Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (113/420), (227/840), (1/8), (39009969/250000000), (114437499/62500000), (-19700000000000000000000/76901999317431959123607), 2⟩],
   [⟨4, (113/420), (227/840), (3/16), (2184443643/10000000000), (114437499/62500000), (-17075000000000000000000/76901999317431959123607), 2⟩],
   (-38762994789894375000000/49430341683513372299437)⟩

theorem checked2 : input2.check 17 strip226Cell2 strip226Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (113/420), (151/560), (-13/16), (-152071121/200000000), (365945623/200000000), (-750000000000000000000/3461647784213529609853), 2⟩],
   [⟨5, (113/420), (151/560), (-3/4), (-6945339731/10000000000), (365945623/200000000), (-2125000000000000000000/11643724365081872324051), 2⟩],
   (-777737806416391687051086783/1096285742694233410473650000)⟩

theorem checked3 : input3.check 17 strip226Cell3 strip226Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (151/560), (227/840), (-13/16), (-3804945469/5000000000), (114437499/62500000), (-17075000000000000000000/76901999317431959123607), 2⟩],
   [⟨5, (151/560), (227/840), (-3/4), (-6953684567/10000000000), (114437499/62500000), (-14450000000000000000000/76901999317431959123607), 2⟩],
   (-622305612178907136925314177/879988605699490461457130000)⟩

theorem checked4 : input4.check 17 strip226Cell4 strip226Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip226Box0.domain 17)
  | 0 => some ⟨strip226Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip226Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip226Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip226Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip226Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip226Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip226
