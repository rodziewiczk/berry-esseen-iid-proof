module

public import Seventeen.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip230

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (23/84), (11/40), (-1/2), (-84542793/200000000), (3682051059/2000000000), (-5875000000000000000000/9205127645331248420779), 3⟩],
   [⟨4, (23/84), (11/40), 0, (349765067/10000000000), (3682051059/2000000000), (-3375000000000000000000/9205127645331248420779), 3⟩],
   (-50797216501651369311080280142260121/41294995337695374843750000000000000)⟩

theorem checked0 : input0.check 17 strip230Cell0 strip230Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (23/84), (11/40), 0, (349765067/10000000000), (3682051059/2000000000), (-3375000000000000000000/9205127645331248420779), 3⟩],
   [⟨4, (23/84), (11/40), (1/8), (1576138233/10000000000), (3682051059/2000000000), (-250000000000000000000/836829785939204401889), 2⟩],
   (-3030684368750000/2969527754620791)⟩

theorem checked1 : input1.check 17 strip230Cell1 strip230Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (23/84), (461/1680), (1/8), (42075077/250000000), (9198933913/5000000000), (-28343750000000000000000/96588806075342079846501), 2⟩],
   [⟨4, (23/84), (461/1680), (3/16), (2307281307/10000000000), (9198933913/5000000000), (-25062500000000000000000/96588806075342079846501), 2⟩],
   (-17575410266043750000/18992372639770885121)⟩

theorem checked2 : input2.check 17 strip230Cell2 strip230Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (461/1680), (11/40), (1/8), (210744877/1250000000), (3682051059/2000000000), (-250000000000000000000/836829785939204401889), 2⟩],
   [⟨4, (461/1680), (11/40), (3/16), (2310124129/10000000000), (3682051059/2000000000), (-2437500000000000000000/9205127645331248420779), 2⟩],
   (-6083323716833750000000/6457347974949830998767)⟩

theorem checked3 : input3.check 17 strip230Cell3 strip230Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (23/84), (461/1680), (-13/16), (-7646418733/10000000000), (9198933913/5000000000), (-25062500000000000000000/96588806075342079846501), 2⟩],
   [⟨5, (23/84), (461/1680), (-3/4), (-7003975631/10000000000), (9198933913/5000000000), (-21781250000000000000000/96588806075342079846501), 2⟩],
   (-15374189424600000000/18992372639770885121)⟩

theorem checked4 : input4.check 17 strip230Cell4 strip230Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (461/1680), (11/40), (-13/16), (-765055789/1000000000), (3682051059/2000000000), (-2437500000000000000000/9205127645331248420779), 2⟩],
   [⟨5, (461/1680), (11/40), (-3/4), (-7010037983/10000000000), (3682051059/2000000000), (-2125000000000000000000/9205127645331248420779), 2⟩],
   (-5339888348955312500000/6457347974949830998767)⟩

theorem checked5 : input5.check 17 strip230Cell5 strip230Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (23/84), (11/40), (-3/4), (-7115626853/10000000000), (3682051059/2000000000), (-2125000000000000000000/9205127645331248420779), 2⟩],
   [⟨5, (23/84), (11/40), (-1/2), (-4507673243/10000000000), (3682051059/2000000000), (-875000000000000000000/9205127645331248420779), 2⟩],
   (-21971790977828459413/31462853590625047500)⟩

theorem checked6 : input6.check 17 strip230Cell6 strip230Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip230Box0.domain 17)
  | 0 => some ⟨strip230Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip230Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip230Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip230Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip230Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip230Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip230Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip230Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip230
