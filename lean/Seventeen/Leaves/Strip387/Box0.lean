module

public import Seventeen.CountPlacement.Strip387

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip387

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨7, (129/280), (97/210), 0, (43921111/10000000000), (4111120917/2000000000), (-35800000000000000000000/86333539239276255766917), 3⟩],
   [⟨7, (129/280), (97/210), (1/2), (5246730791/10000000000), (4111120917/2000000000), (-14800000000000000000000/86333539239276255766917), 2⟩],
   (-15852053165922585318721993502287344234381/30399700729165168484035000000000000000000)⟩

theorem checked0 : input0.check 17 strip387Cell0 strip387Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (129/280), (97/210), (-1/2), (-5086782329/10000000000), (4111120917/2000000000), (-14800000000000000000000/86333539239276255766917), 2⟩],
   [⟨8, (129/280), (155/336), 0, 0, (10276857253/5000000000), (3312500000000000000000/43162800466663934313411), 2⟩, ⟨8, (155/336), (97/210), 0, 0, (4111120917/2000000000), (250000000000000000000/3481191099057025740057), 2⟩],
   (820340937500/3034184438529)⟩

theorem checked1 : input1.check 17 strip387Cell1 strip387Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (129/280), (155/336), 0, 0, (10276857253/5000000000), (3312500000000000000000/43162800466663934313411), 2⟩, ⟨8, (155/336), (97/210), 0, 0, (4111120917/2000000000), (250000000000000000000/3481191099057025740057), 2⟩],
   [⟨8, (129/280), (97/210), (1/2), (2489471089/5000000000), (4111120917/2000000000), (34000000000000000000000/107916924070767797941767), 3⟩],
   (15574131429122675227/30341844385290000000)⟩

theorem checked2 : input2.check 17 strip387Cell2 strip387Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip387Box0.domain 17)
  | 0 => some ⟨strip387Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip387Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip387Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip387Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip387
