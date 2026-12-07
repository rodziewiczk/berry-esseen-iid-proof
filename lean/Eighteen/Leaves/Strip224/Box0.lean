module

public import Eighteen.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip224

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (4/15), (15/56), (-5/8), (-2920542803/5000000000), (939411317/500000000), (-31250000000000000000000/131517584375222488391361), 2⟩],
   [⟨5, (4/15), (15/56), (-1/2), (-2286500147/5000000000), (939411317/500000000), (-2500000000000000000000/14613064930580276487929), 2⟩],
   (-2850084301165890651015070731423121071/4682855189400014770000000000000000000)⟩

theorem checked0 : input0.check 18 strip224Cell0 strip224Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (4/15), (15/56), (-1/2), (-2286500147/5000000000), (939411317/500000000), (-2500000000000000000000/14613064930580276487929), 2⟩],
   [⟨5, (4/15), (15/56), (-3/8), (-411300553/1250000000), (939411317/500000000), (-13750000000000000000000/131517584375222488391361), 2⟩],
   (-333699947068359375/936571037880002954)⟩

theorem checked1 : input1.check 18 strip224Cell1 strip224Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (4/15), (449/1680), (-3/8), (-3170863253/10000000000), (4693741593/2500000000), (-3250000000000000000000/32856191145576353070999), 2⟩],
   [⟨5, (4/15), (449/1680), (-5/16), (-2525090733/10000000000), (4693741593/2500000000), (-718750000000000000000/10952063715192117690333), 2⟩],
   (-288866532234375000/1246299085386198217)⟩

theorem checked2 : input2.check 18 strip224Cell2 strip224Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (449/1680), (15/56), (-3/8), (-3182925553/10000000000), (939411317/500000000), (-13750000000000000000000/131517584375222488391361), 2⟩],
   [⟨5, (449/1680), (15/56), (-5/16), (-1269150183/5000000000), (939411317/500000000), (-3125000000000000000000/43839194791740829463787), 2⟩],
   (-5957968976205750000000/23530027612999879669633)⟩

theorem checked3 : input3.check 18 strip224Cell3 strip224Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (4/15), (449/1680), (-5/16), (-2525090733/10000000000), (4693741593/2500000000), (-718750000000000000000/10952063715192117690333), 2⟩],
   [⟨5, (4/15), (449/1680), (-1/4), (-938953007/5000000000), (4693741593/2500000000), (-1062500000000000000000/32856191145576353070999), 2⟩],
   (-257477940826171875/2492598170772396434)⟩

theorem checked4 : input4.check 18 strip224Cell4 strip224Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (449/1680), (15/56), (-5/16), (-1269150183/5000000000), (939411317/500000000), (-3125000000000000000000/43839194791740829463787), 2⟩],
   [⟨5, (449/1680), (15/56), (-1/4), (-1892144919/10000000000), (939411317/500000000), (-5000000000000000000000/131517584375222488391361), 2⟩],
   (-2944456234842937500000/23530027612999879669633)⟩

theorem checked5 : input5.check 18 strip224Cell5 strip224Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (4/15), (15/56), (-1/4), (-399771873/2000000000), (939411317/500000000), (-5000000000000000000000/131517584375222488391361), 2⟩],
   [⟨5, (4/15), (15/56), 0, (587640511/10000000000), (939411317/500000000), (78125000000000000000/821984902530949826207), 2⟩],
   (10199850941182154229/31132051364480000000)⟩

theorem checked6 : input6.check 18 strip224Cell6 strip224Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip224Box0.domain 18)
  | 0 => some ⟨strip224Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip224Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip224Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip224Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip224Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip224Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip224Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip224Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip224
