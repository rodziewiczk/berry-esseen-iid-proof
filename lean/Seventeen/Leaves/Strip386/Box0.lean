module

public import Seventeen.CountPlacement.Strip386

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip386

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨7, (193/420), (129/280), 0, (27009909/10000000000), (20551794947/10000000000), (-1820312500000000000000/4495705143673153086369), 3⟩],
   [⟨7, (193/420), (129/280), (1/2), (5224895171/10000000000), (20551794947/10000000000), (-242187500000000000000/1498568381224384362123), 2⟩],
   (-5577889431072104804744261981160145956907/11393172788226244210121250000000000000000)⟩

theorem checked0 : input0.check 17 strip386Cell0 strip386Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (193/420), (129/280), (-1/2), (-254186279/500000000), (20551794947/10000000000), (-242187500000000000000/1498568381224384362123), 2⟩],
   [⟨8, (193/420), (129/280), 0, (91161/400000000), (20551794947/10000000000), (5875000000000000000000/71931282313218764970079), 2⟩],
   (1323716100000/4366721098367)⟩

theorem checked1 : input1.check 17 strip386Cell1 strip386Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨8, (193/420), (129/280), 0, (91161/400000000), (20551794947/10000000000), (5875000000000000000000/71931282313218764970079), 2⟩],
   [⟨8, (193/420), (129/280), (1/2), (2492228811/5000000000), (20551794947/10000000000), (23375000000000000000000/71931282313218764970079), 3⟩],
   (113072236647317182809/218336054918350000000)⟩

theorem checked2 : input2.check 17 strip386Cell2 strip386Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip386Box0.domain 17)
  | 0 => some ⟨strip386Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip386Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip386Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip386Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip386
