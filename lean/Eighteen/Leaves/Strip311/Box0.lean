module

public import Eighteen.CountPlacement.Strip311

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip311

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (311/840), (89/240), 0, 0, (2561642387/1250000000), (-250000000000000000000/759005151620855497579), 2⟩, ⟨6, (89/240), (13/35), 0, 0, (512496889/250000000), (-16000000000000000000000/47833042970174247293277), 2⟩],
   [⟨6, (311/840), (13/35), (1/2), (5033803577/10000000000), (512496889/250000000), (-13000000000000000000000/143499128910522741879831), 2⟩],
   (-30606395372015208341120809546806080019/115051375441516389733437500000000000000)⟩

theorem checked0 : input0.check 18 strip311Cell0 strip311Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (311/840), (13/35), (-1/2), (-250265613/500000000), (512496889/250000000), (-13000000000000000000000/143499128910522741879831), 2⟩],
   [⟨7, (311/840), (13/35), 0, (83917373/5000000000), (512496889/250000000), (195312500000000000/1273962437324707473), 2⟩],
   (1169595000000/1966361853053)⟩

theorem checked1 : input1.check 18 strip311Cell1 strip311Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (311/840), (13/35), 0, (83917373/5000000000), (512496889/250000000), (195312500000000000/1273962437324707473), 2⟩],
   [⟨7, (311/840), (13/35), (1/2), (514404491/1000000000), (512496889/250000000), (1855468750000000000/4671195603523927401), 3⟩],
   (8679937866401717811/9831809265265000000)⟩

theorem checked2 : input2.check 18 strip311Cell2 strip311Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip311Box0.domain 18)
  | 0 => some ⟨strip311Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip311Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip311Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip311Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip311
