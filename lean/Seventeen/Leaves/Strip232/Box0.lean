module

public import Seventeen.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip232

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (29/105), (233/840), (-1/2), (-1047215603/2500000000), (18459395749/10000000000), (-51050000000000000000000/77529462132336689220669), 4⟩],
   [⟨4, (29/105), (233/840), 0, (18283767/500000000), (18459395749/10000000000), (-30050000000000000000000/77529462132336689220669), 3⟩],
   (-33455215800105736833156157214477023599/25639847084965188338750000000000000000)⟩

theorem checked0 : input0.check 17 strip232Cell0 strip232Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (29/105), (233/840), 0, (18283767/500000000), (18459395749/10000000000), (-30050000000000000000000/77529462132336689220669), 3⟩],
   [⟨4, (29/105), (233/840), (1/8), (794907429/5000000000), (18459395749/10000000000), (-24800000000000000000000/77529462132336689220669), 2⟩],
   (-44561763302970703125/41023755335944301342)⟩

theorem checked1 : input1.check 17 strip232Cell1 strip232Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (29/105), (233/840), (1/8), (794907429/5000000000), (18459395749/10000000000), (-24800000000000000000000/77529462132336689220669), 2⟩],
   [⟨4, (29/105), (233/840), (3/16), (44245077/200000000), (18459395749/10000000000), (-22175000000000000000000/77529462132336689220669), 2⟩],
   (-264603395387625000000/266654409683637958723)⟩

theorem checked2 : input2.check 17 strip232Cell2 strip232Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (29/105), (233/840), (-13/16), (-971267751/1250000000), (18459395749/10000000000), (-22175000000000000000000/77529462132336689220669), 2⟩],
   [⟨5, (29/105), (233/840), (-3/4), (-356832263/500000000), (18459395749/10000000000), (-19550000000000000000000/77529462132336689220669), 2⟩],
   (-938189719542345703125/1066617638734551834892)⟩

theorem checked3 : input3.check 17 strip232Cell3 strip232Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (29/105), (233/840), (-3/4), (-356832263/500000000), (18459395749/10000000000), (-19550000000000000000000/77529462132336689220669), 2⟩],
   [⟨5, (29/105), (233/840), (-1/2), (-4555340197/10000000000), (18459395749/10000000000), (-9050000000000000000000/77529462132336689220669), 2⟩],
   (-327000380070230273802087/470782957786284947814400)⟩

theorem checked4 : input4.check 17 strip232Cell4 strip232Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip232Box0.domain 17)
  | 0 => some ⟨strip232Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip232Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip232Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip232Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip232Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip232Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip232
