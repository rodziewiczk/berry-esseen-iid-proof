module

public import Seventeen.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip280

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (1/3), (281/840), (-1/2), (-22993753/50000000), (4863447669/2500000000), (-1557812500000000000000/2553310025721505627731), 3⟩],
   [⟨5, (1/3), (281/840), 0, (30144173/5000000000), (4863447669/2500000000), (-901562500000000000000/2553310025721505627731), 3⟩],
   (-11345622758831243857775373763054790751/10427301169909587925000000000000000000)⟩

theorem checked0 : input0.check 17 strip280Cell0 strip280Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (1/3), (281/840), 0, (30144173/5000000000), (4863447669/2500000000), (-901562500000000000000/2553310025721505627731), 3⟩],
   [⟨5, (1/3), (281/840), (1/8), (1300595573/10000000000), (4863447669/2500000000), (-737500000000000000000/2553310025721505627731), 2⟩],
   (-116836537074609375/128336014398887236)⟩

theorem checked1 : input1.check 17 strip280Cell1 strip280Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (1/3), (187/560), (1/8), (703251331/5000000000), (3889033181/2000000000), (-19312500000000000000000/68058080657324478008827), 2⟩],
   [⟨5, (1/3), (187/560), (5/32), (344195541/2000000000), (3889033181/2000000000), (-1656250000000000000000/6187098241574952546257), 2⟩],
   (-2604558952058984375/2962193384530960536)⟩

theorem checked2 : input2.check 17 strip280Cell2 strip280Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(65/64),
   [(-1/4), (10707/8192)],
   [⟨5, (1/3), (187/560), (5/32), (344195541/2000000000), (3889033181/2000000000), (-1656250000000000000000/6187098241574952546257), 2⟩],
   [⟨5, (1/3), (187/560), (3/16), (127300533/625000000), (3889033181/2000000000), (-17125000000000000000000/68058080657324478008827), 2⟩],
   (-4912791762684765625/5924386769061921072)⟩

theorem checked3 : input3.check 17 strip280Cell3 strip280Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (187/560), (281/840), (1/8), (1377172/9765625), (4863447669/2500000000), (-737500000000000000000/2553310025721505627731), 2⟩],
   [⟨5, (187/560), (281/840), (3/16), (2040518389/10000000000), (4863447669/2500000000), (-655468750000000000000/2553310025721505627731), 2⟩],
   (-24452666421369375000000/29092587356094546694267)⟩

theorem checked4 : input4.check 17 strip280Cell4 strip280Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (1/3), (281/840), (-13/16), (-2017560677/2500000000), (4863447669/2500000000), (-655468750000000000000/2553310025721505627731), 2⟩],
   [⟨6, (1/3), (281/840), (-3/4), (-1858967737/2500000000), (4863447669/2500000000), (-573437500000000000000/2553310025721505627731), 2⟩],
   (-2410105508279296875/3336736374371068136)⟩

theorem checked5 : input5.check 17 strip280Cell5 strip280Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (1/3), (281/840), (-3/4), (-1858967737/2500000000), (4863447669/2500000000), (-573437500000000000000/2553310025721505627731), 2⟩],
   [⟨6, (1/3), (281/840), (-1/2), (-4858815107/10000000000), (4863447669/2500000000), (-245312500000000000000/2553310025721505627731), 2⟩],
   (-82285382039736952362836781/133469454974842725440000000)⟩

theorem checked6 : input6.check 17 strip280Cell6 strip280Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip280Box0.domain 17)
  | 0 => some ⟨strip280Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip280Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip280Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip280Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip280Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip280Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip280Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip280Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip280
