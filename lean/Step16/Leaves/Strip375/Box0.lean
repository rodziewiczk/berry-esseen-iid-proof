module

public import Step16.CountPlacement.Strip375

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip375

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (25/56), (47/105), (-1/2), (-5101428427/10000000000), (248624333/125000000), (-34750000000/104422219839), 3⟩],
   [⟨7, (25/56), (1501/3360), 0, 0, (3977230403/2000000000), (-7750000000/104402298063), 2⟩, ⟨7, (1501/3360), (751/1680), 0, 0, (19887424097/10000000000), (-1000000000/13051122063), 2⟩, ⟨7, (751/1680), (501/1120), 0, 0, (19888688971/10000000000), (-1375000000/17402602847), 2⟩, ⟨7, (501/1120), (47/105), 0, 0, (248624333/125000000), (-8500000000/104422219839), 2⟩],
   (-28999645755627104310373505758186299/129997103827077479858398437500000000)⟩

theorem checked0 : input0.check 16 strip375Cell0 strip375Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (25/56), (1501/3360), 0, 0, (3977230403/2000000000), (-7750000000/104402298063), 2⟩, ⟨7, (1501/3360), (751/1680), 0, 0, (19887424097/10000000000), (-1000000000/13051122063), 2⟩, ⟨7, (751/1680), (501/1120), 0, 0, (19888688971/10000000000), (-1375000000/17402602847), 2⟩, ⟨7, (501/1120), (47/105), 0, 0, (248624333/125000000), (-8500000000/104422219839), 2⟩],
   [⟨7, (25/56), (47/105), (1/2), (985349827/2000000000), (248624333/125000000), (3550000000000000000000/20884443972005221110993), 2⟩],
   (89364800000/154107763611)⟩

theorem checked1 : input1.check 16 strip375Cell1 strip375Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨8, (25/56), (47/105), (-1/2), (-228481381/500000000), (248624333/125000000), (3550000000000000000000/20884443972005221110993), 2⟩],
   [⟨8, (25/56), (47/105), 0, (775753187/10000000000), (248624333/125000000), (8800000000000000000000/20884443972005221110993), 3⟩],
   (4365648637547095052/7524793145068359375)⟩

theorem checked2 : input2.check 16 strip375Cell2 strip375Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip375Box0.domain 16)
  | 0 => some ⟨strip375Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip375Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip375Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip375Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip375
