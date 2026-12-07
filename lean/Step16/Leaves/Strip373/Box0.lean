module

public import Step16.CountPlacement.Strip373

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip373

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (373/840), (187/420), (-1/2), (-5108520581/10000000000), (397593669/200000000), (-16375000000/52184169051), 2⟩],
   [⟨7, (373/840), (1493/3360), 0, 0, (3975143147/2000000000), (-5750000000/104347507593), 2⟩, ⟨7, (1493/3360), (249/560), 0, 0, (795081821/400000000), (-2000000000/34784829667), 2⟩, ⟨7, (249/560), (299/672), 0, 0, (621199003/312500000), (-6250000000/104361432483), 2⟩, ⟨7, (299/672), (187/420), 0, 0, (397593669/200000000), (-3250000000/52184169051), 2⟩],
   (-118533089829517142468609795365766579619/724775863664186115586562500000000000000)⟩

theorem checked0 : input0.check 16 strip373Cell0 strip373Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (373/840), (1493/3360), 0, 0, (3975143147/2000000000), (-5750000000/104347507593), 2⟩, ⟨7, (1493/3360), (249/560), 0, 0, (795081821/400000000), (-2000000000/34784829667), 2⟩, ⟨7, (249/560), (299/672), 0, 0, (621199003/312500000), (-6250000000/104361432483), 2⟩, ⟨7, (299/672), (187/420), 0, 0, (397593669/200000000), (-3250000000/52184169051), 2⟩],
   [⟨7, (373/840), (187/420), (1/2), (197012633/400000000), (397593669/200000000), (79000000000000000000000/417473352492104368338123), 3⟩],
   (42550955005856179113/72123706339839250000)⟩

theorem checked1 : input1.check 16 strip373Cell1 strip373Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip373Box0.domain 16)
  | 0 => some ⟨strip373Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip373Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip373Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip373
