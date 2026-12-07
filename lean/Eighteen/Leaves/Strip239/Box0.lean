module

public import Eighteen.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip239

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [(5/4)],
   [⟨5, (239/840), (2/7), (-3/4), (-883111973/1250000000), (383325939/200000000), (-31250000000000000000000/67082039317174676620581), 3⟩],
   [⟨5, (239/840), (2/7), (-5/8), (-2956269377/5000000000), (383325939/200000000), (-26875000000000000000000/67082039317174676620581), 3⟩],
   (-4635177764942704718011650185330260893/3504756098859949483400000000000000000)⟩

theorem checked0 : input0.check 18 strip239Cell0 strip239Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨5, (239/840), (2/7), (-5/8), (-2956269377/5000000000), (383325939/200000000), (-26875000000000000000000/67082039317174676620581), 3⟩],
   [⟨5, (239/840), (2/7), (-1/2), (-1182421637/2500000000), (383325939/200000000), (-2500000000000000000000/7453559924130519624509), 2⟩],
   (-19727516312437500000/17523780494299747417)⟩

theorem checked1 : input1.check 18 strip239Cell1 strip239Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨5, (239/840), (2/7), (-1/2), (-1182421637/2500000000), (383325939/200000000), (-2500000000000000000000/7453559924130519624509), 2⟩],
   [⟨5, (239/840), (2/7), (-3/8), (-3520683733/10000000000), (383325939/200000000), (-18125000000000000000000/67082039317174676620581), 2⟩],
   (-16171717188375000000/17523780494299747417)⟩

theorem checked2 : input2.check 18 strip239Cell2 strip239Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [(3/2)],
   [⟨5, (239/840), (479/1680), (-3/8), (-681710393/2000000000), (19154297621/10000000000), (-7100000000000000000000/26816016666082946334417), 2⟩],
   [⟨5, (239/840), (479/1680), (-5/16), (-2794715697/10000000000), (19154297621/10000000000), (-2075000000000000000000/8938672222027648778139), 2⟩],
   (-14107826803518000000000/17073050138694856209011)⟩

theorem checked3 : input3.check 18 strip239Cell3 strip239Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [(3/2)],
   [⟨5, (479/1680), (2/7), (-3/8), (-682484377/2000000000), (383325939/200000000), (-18125000000000000000000/67082039317174676620581), 2⟩],
   [⟨5, (479/1680), (2/7), (-5/16), (-2799560723/10000000000), (383325939/200000000), (-5312500000000000000000/22360679772391558873527), 2⟩],
   (-59231843267625000000/70183327083732582337)⟩

theorem checked4 : input4.check 18 strip239Cell4 strip239Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (239/840), (2/7), (-5/16), (-726955643/2500000000), (383325939/200000000), (-5312500000000000000000/22360679772391558873527), 2⟩],
   [⟨5, (239/840), (2/7), (-1/4), (-1145097659/5000000000), (383325939/200000000), (-13750000000000000000000/67082039317174676620581), 2⟩],
   (-12459994245562500000/17523780494299747417)⟩

theorem checked5 : input5.check 18 strip239Cell5 strip239Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (239/840), (2/7), (-1/4), (-1145097659/5000000000), (383325939/200000000), (-13750000000000000000000/67082039317174676620581), 2⟩],
   [⟨5, (239/840), (2/7), 0, (215137119/10000000000), (383325939/200000000), (-5000000000000000000000/67082039317174676620581), 2⟩],
   (-23164255892731812861177/35047560988599494834000)⟩

theorem checked6 : input6.check 18 strip239Cell6 strip239Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip239Box0.domain 18)
  | 0 => some ⟨strip239Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip239Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip239Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip239Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip239Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip239Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip239Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip239Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip239
