module

public import Eighteen.CountPlacement.Strip408

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip408

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨8, (17/35), (409/840), 0, (1455177/625000000), (4241185337/2000000000), (-53500000000000000000000/148441486782038869359549), 3⟩],
   [⟨8, (17/35), (409/840), (1/2), (5217929523/10000000000), (4241185337/2000000000), (-18500000000000000000000/148441486782038869359549), 2⟩],
   (-564846655627665000553872308575422177/1468918832590275760000000000000000000)⟩

theorem checked0 : input0.check 18 strip408Cell0 strip408Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨9, (17/35), (409/840), (-1/2), (-5027620101/10000000000), (4241185337/2000000000), (-18500000000000000000000/148441486782038869359549), 2⟩],
   [⟨9, (17/35), (409/840), 0, (69419303/10000000000), (4241185337/2000000000), (9375000000000000000/84341753870325194411), 2⟩],
   (2778796409455430581/6797223923120000000)⟩

theorem checked1 : input1.check 18 strip408Cell1 strip408Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨9, (242892576663089/500000000000000), (409/840), 0, (20451971/2500000000), (4241185337/2000000000), (9375000000000000000/84341753870325194411), 2⟩],
   [⟨9, (242892576663089/500000000000000), (409/840), (1/2), (2520925047/5000000000), (4241185337/2000000000), (321875000000000000000/927759292573577138521), 3⟩],
   (3544383175325804312500000000000000000/8670033625297829833784560488675637633)⟩

theorem checked2 : input2.check 18 strip408Cell2 strip408Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip408Box0.domain 18)
  | 0 => some ⟨strip408Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip408Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip408Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip408Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip408
