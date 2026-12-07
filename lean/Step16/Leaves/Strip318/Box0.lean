module

public import Step16.CountPlacement.Strip318

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip318

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [(-1/4), (10339/8192)],
   [⟨5, (53/140), (319/840), 0, (167703833/5000000000), (77652403/40000000), (-56500000000/101918778927), 3⟩],
   [⟨5, (53/140), (319/840), (1/2), (5501328443/10000000000), (77652403/40000000), (-30250000000/101918778927), 2⟩],
   (-381674272380609335913660304216755657/436850508520850679687500000000000000)⟩

theorem checked0 : input0.check 16 strip318Cell0 strip318Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (53/140), (319/840), (-1/2), (-507599329/1000000000), (77652403/40000000), (-30250000000/101918778927), 2⟩],
   [⟨6, (53/140), (91/240), 0, 0, (19407186527/10000000000), (-500000000/14555389893), 2⟩, ⟨6, (91/240), (319/840), 0, 0, (77652403/40000000), (-4000000000/101918778927), 2⟩],
   (-168805343920000000/1845256547992073271)⟩

theorem checked1 : input1.check 16 strip318Cell1 strip318Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (53/140), (91/240), 0, 0, (19407186527/10000000000), (-500000000/14555389893), 2⟩, ⟨6, (91/240), (319/840), 0, 0, (77652403/40000000), (-4000000000/101918778927), 2⟩],
   [⟨6, (53/140), (319/840), (1/2), (4957645457/10000000000), (77652403/40000000), (22250000000000000000000/101918778948025479694737), 3⟩],
   (2411895432381482159/7454926961840000000)⟩

theorem checked2 : input2.check 16 strip318Cell2 strip318Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip318Box0.domain 16)
  | 0 => some ⟨strip318Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip318Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip318Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip318Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip318
