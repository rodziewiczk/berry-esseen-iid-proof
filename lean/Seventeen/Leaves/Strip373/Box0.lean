module

public import Seventeen.CountPlacement.Strip373

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip373

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (373/840), (1493/3360), 0, 0, (512185471/250000000), (-116312500000000000000000/430235795575810922809881), 2⟩, ⟨7, (1493/3360), (249/560), 0, 0, (5122197389/2500000000), (-39125000000000000000000/143421526886136816779539), 2⟩, ⟨7, (249/560), (299/672), 0, 0, (20490152831/10000000000), (-118437500000000000000000/430293209368106020717011), 2⟩, ⟨7, (299/672), (187/420), 0, 0, (20491508667/10000000000), (-59750000000000000000000/215160840982326644179467), 2⟩],
   [⟨7, (373/840), (187/420), (1/2), (5004711759/10000000000), (20491508667/10000000000), (-7250000000000000000000/215160840982326644179467), 2⟩],
   (-5175965102339350571100214249581866794731/67668818391020078158000000000000000000000)⟩

theorem checked0 : input0.check 17 strip373Cell0 strip373Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨8, (373/840), (187/420), (-1/2), (-2493618883/5000000000), (20491508667/10000000000), (-7250000000000000000000/215160840982326644179467), 2⟩],
   [⟨8, (373/840), (187/420), 0, (200160213/10000000000), (20491508667/10000000000), (45250000000000000000000/215160841025671437417507), 2⟩],
   (41740124843033546643/72123706339839250000)⟩

theorem checked1 : input1.check 17 strip373Cell1 strip373Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip373Box0.domain 17)
  | 0 => some ⟨strip373Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip373Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip373Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip373
