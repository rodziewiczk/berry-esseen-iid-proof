module

public import Step16.CountPlacement.Strip368

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip368

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (46/105), (123/280), (-1/2), (-5116557397/10000000000), (9926001723/5000000000), (-9250000000/34741006027), 2⟩],
   [⟨7, (46/105), (491/1120), 0, 0, (2480950221/1250000000), (-250000000/34733303087), 2⟩, ⟨7, (491/1120), (737/1680), 0, 0, (19849076243/10000000000), (-50000000/5210382513), 2⟩, ⟨7, (737/1680), (295/672), 0, 0, (4962635867/2500000000), (-625000000/52107676593), 2⟩, ⟨7, (295/672), (123/280), 0, 0, (9926001723/5000000000), (-500000000/34741006027), 2⟩],
   (-62867131812687672230642401566848137/4230729741405726065088000000000000000)⟩

theorem checked0 : input0.check 16 strip368Cell0 strip368Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (46/105), (491/1120), 0, 0, (2480950221/1250000000), (-250000000/34733303087), 2⟩, ⟨7, (491/1120), (737/1680), 0, 0, (19849076243/10000000000), (-50000000/5210382513), 2⟩, ⟨7, (737/1680), (295/672), 0, 0, (4962635867/2500000000), (-625000000/52107676593), 2⟩, ⟨7, (295/672), (123/280), 0, 0, (9926001723/5000000000), (-500000000/34741006027), 2⟩],
   [⟨7, (46/105), (123/280), (1/2), (1233207903/2500000000), (9926001723/5000000000), (16500000000000000000000/69482012068017370503017), 3⟩],
   (662455488287095992153/1077247395771200000000)⟩

theorem checked1 : input1.check 16 strip368Cell1 strip368Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip368Box0.domain 16)
  | 0 => some ⟨strip368Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip368Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip368Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip368
