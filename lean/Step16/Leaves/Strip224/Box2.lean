module

public import Step16.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip224

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), (-1/2), (-4518928623/10000000000), (17713709669/10000000000), (-13750000000/30998991919), 3⟩],
   [⟨4, (4/15), (15/56), 0, (306329839/10000000000), (17713709669/10000000000), (-5000000000/30998991919), 2⟩],
   (-17952620201330244798177506752672206751/32488023755475520320000000000000000000)⟩

theorem checked6 : input6.check 16 strip224Cell6 strip224Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (4/15), (15/56), 0, (306329839/10000000000), (17713709669/10000000000), (-5000000000/30998991919), 2⟩],
   [⟨4, (4/15), (15/56), (1/4), (564606923/2000000000), (17713709669/10000000000), (-625000000/30998991919), 2⟩],
   (-3537060218750000/101525074235861001)⟩

theorem checked7 : input7.check 16 strip224Cell7 strip224Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨4, (4/15), (15/56), (1/4), (564606923/2000000000), (17713709669/10000000000), (-625000000/30998991919), 2⟩],
   [⟨4, (4/15), (15/56), (1/2), (5346899029/10000000000), (17713709669/10000000000), (7500000000000000000000/61997983852015499495963), 2⟩],
   (11023208764825899087/31132051364480000000)⟩

theorem checked8 : input8.check 16 strip224Cell8 strip224Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip224Box2.domain 16)
  | 6 => some ⟨strip224Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip224Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip224Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip224Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip224
