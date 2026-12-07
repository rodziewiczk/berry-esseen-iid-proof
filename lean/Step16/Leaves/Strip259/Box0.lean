module

public import Step16.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip259

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨4, (37/120), (13/42), (1/8), (1677456039/10000000000), (924594659/500000000), (-21718750000/48541219587), 3⟩],
   [⟨4, (37/120), (13/42), (3/16), (1150327631/5000000000), (924594659/500000000), (-20078125000/48541219587), 3⟩],
   (-11781486772192349427281188630872052269/9216523104415086705680000000000000000)⟩

theorem checked0 : input0.check 16 strip259Cell0 strip259Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (37/120), (13/42), (-13/16), (-3924806381/5000000000), (924594659/500000000), (-20078125000/48541219587), 3⟩],
   [⟨5, (37/120), (13/42), (-3/4), (-7258918239/10000000000), (924594659/500000000), (-18437500000/48541219587), 3⟩],
   (-135018793321396875000/115206538805188583821)⟩

theorem checked1 : input1.check 16 strip259Cell1 strip259Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (37/120), (13/42), (-3/4), (-7258918239/10000000000), (924594659/500000000), (-18437500000/48541219587), 3⟩],
   [⟨5, (37/120), (13/42), (-1/2), (-2412936553/5000000000), (924594659/500000000), (-11875000000/48541219587), 2⟩],
   (-86880101993100000000/115206538805188583821)⟩

theorem checked2 : input2.check 16 strip259Cell2 strip259Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (37/120), (13/42), (-1/2), (-2412936553/5000000000), (924594659/500000000), (-11875000000/48541219587), 2⟩],
   [⟨5, (37/120), (13/42), 0, (240944691/10000000000), (924594659/500000000), (2000000000000000000000/77665951356019416487839), 2⟩],
   (-464568828172971737483367/720040867532428648881250)⟩

theorem checked3 : input3.check 16 strip259Cell3 strip259Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip259Box0.domain 16)
  | 0 => some ⟨strip259Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip259Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip259Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip259Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip259Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip259
