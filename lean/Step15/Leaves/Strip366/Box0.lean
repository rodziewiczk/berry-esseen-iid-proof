module

public import Step15.CountPlacement.Strip366

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip366

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (61/140), (293/672), 0, 0, (9602841839/5000000000), (-18906250000000000000000/67219892866285884675349), 2⟩, ⟨6, (293/672), (733/1680), 0, 0, (19207167539/10000000000), (-38125000000000000000000/134450172752448678789517), 2⟩, ⟨6, (733/1680), (489/1120), 0, 0, (1920864437/1000000000), (-312500000000000000000/1093174882650993289987), 2⟩, ⟨6, (489/1120), (367/840), 0, 0, (1921011417/1000000000), (-775000000000000000000/2689415983468845139747), 2⟩],
   [⟨6, (61/140), (367/840), (1/2), (5034250853/10000000000), (1921011417/1000000000), (-75000000000000000000/2689415983468845139747), 2⟩],
   (-88934885328641978784497821942887511/1605357915959327351000000000000000000)⟩

theorem checked0 : input0.check 15 strip366Cell0 strip366Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨7, (61/140), (367/840), (-1/2), (-1232267431/2500000000), (1921011417/1000000000), (-75000000000000000000/2689415983468845139747), 2⟩],
   [⟨7, (61/140), (367/840), 0, (9162989/312500000), (1921011417/1000000000), (976562500000000000000/4202212475018370644433), 3⟩],
   (36801775619095347/108024491605000000)⟩

theorem checked1 : input1.check 15 strip366Cell1 strip366Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip366Box0.domain 15)
  | 0 => some ⟨strip366Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip366Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip366Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip366
