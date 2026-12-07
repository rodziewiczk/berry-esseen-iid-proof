module

public import Eighteen.CountPlacement.Strip358

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip358

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (179/420), (1433/3360), 0, 0, (4196535713/2000000000), (-23687500000000000000000/73439374963788639222039), 2⟩, ⟨7, (1433/3360), (239/560), 0, 0, (10492275767/5000000000), (-47750000000000000000000/146891860709776881749757), 2⟩, ⟨7, (239/560), (359/840), 0, 0, (20988274181/10000000000), (-24250000000000000000000/73458959629596483593889), 2⟩],
   [⟨7, (179/420), (359/840), (1/2), (1005148789/2000000000), (20988274181/10000000000), (-750000000000000000000/8162106625510720399321), 2⟩],
   (-43929793627062140837348519457723035553/162635870622427810896250000000000000000)⟩

theorem checked0 : input0.check 18 strip358Cell0 strip358Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (179/420), (359/840), (-1/2), (-2539452939/5000000000), (20988274181/10000000000), (-750000000000000000000/8162106625510720399321), 2⟩],
   [⟨8, (179/420), (359/840), 0, (31617419/5000000000), (20988274181/10000000000), (268750000000000000000/1836473991111576011041), 2⟩],
   (115615710000000/213331909123747)⟩

theorem checked1 : input1.check 18 strip358Cell1 strip358Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (179/420), (359/840), 0, (31617419/5000000000), (20988274181/10000000000), (268750000000000000000/1836473991111576011041), 2⟩],
   [⟨8, (179/420), (359/840), (1/2), (5022432273/10000000000), (20988274181/10000000000), (706250000000000000000/1836473991111576011041), 3⟩],
   (681318346045430890881/1066659545618735000000)⟩

theorem checked2 : input2.check 18 strip358Cell2 strip358Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip358Box0.domain 18)
  | 0 => some ⟨strip358Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip358Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip358Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip358Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip358
