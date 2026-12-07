module

public import Eighteen.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip226

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (113/420), (227/840), 0, (533340429/10000000000), (18840834399/10000000000), (-12100000000000000000000/26377168155141975679683), 3⟩],
   [⟨4, (113/420), (227/840), (1/4), (2991227747/10000000000), (18840834399/10000000000), (-8600000000000000000000/26377168155141975679683), 2⟩],
   (-8312098088087985850491542880722789202777/7096560719609812576100000000000000000000)⟩

theorem checked0 : input0.check 18 strip226Cell0 strip226Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [0],
   [⟨4, (113/420), (227/840), (1/4), (2991227747/10000000000), (18840834399/10000000000), (-8600000000000000000000/26377168155141975679683), 2⟩],
   [⟨4, (113/420), (227/840), (1/2), (694702489/1250000000), (18840834399/10000000000), (-1700000000000000000000/8792389385047325226561), 2⟩],
   (-49544552588870813132235969/70965607196098125761000000)⟩

theorem checked1 : input1.check 18 strip226Cell1 strip226Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (538109883679623/2000000000000000), (227/840), (-1/2), (-4606163379/10000000000), (18840834399/10000000000), (-1700000000000000000000/8792389385047325226561), 2⟩],
   [⟨5, (538109883679623/2000000000000000), (227/840), 0, (261743989/5000000000), (18840834399/10000000000), (14843750000000000000/206071626258499139061), 2⟩],
   (-12726628377294065438496293184942553854021808911093/17587159767519845399254030934605215285424454000000)⟩

theorem checked2 : input2.check 18 strip226Cell2 strip226Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip226Box0.domain 18)
  | 0 => some ⟨strip226Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip226Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip226Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip226Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip226
