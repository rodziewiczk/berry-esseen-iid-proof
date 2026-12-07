module

public import Step16.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip260

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨4, (13/42), (247792283397119/800000000000000), (1/8), (1857586969/10000000000), (9247729823/5000000000), (-41542283397119/92477298220000), 3⟩],
   [⟨4, (13/42), (247792283397119/800000000000000), (3/16), (1241733493/5000000000), (9247729823/5000000000), (-38417283397119/92477298220000), 3⟩],
   (-235442063396168603983500196223529764140000/179651660998310137993830365824449786300031)⟩

theorem checked0 : input0.check 16 strip260Cell0 strip260Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (13/42), (87/280), (-13/16), (-1961025571/2500000000), (18511441581/10000000000), (-2743750000/6479004553), 3⟩],
   [⟨5, (13/42), (87/280), (-3/4), (-725655337/1000000000), (18511441581/10000000000), (-2525000000/6479004553), 3⟩],
   (-18917815599731057090503031330801126963/15758361607825635019000000000000000000)⟩

theorem checked1 : input1.check 16 strip260Cell1 strip260Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (13/42), (87/280), (-3/4), (-725655337/1000000000), (18511441581/10000000000), (-2525000000/6479004553), 3⟩],
   [⟨5, (13/42), (87/280), (-1/2), (-2417250587/5000000000), (18511441581/10000000000), (-1650000000/6479004553), 2⟩],
   (-12320647116837500000/15758361607825635019)⟩

theorem checked2 : input2.check 16 strip260Cell2 strip260Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (13/42), (87/280), (-1/2), (-2417250587/5000000000), (18511441581/10000000000), (-1650000000/6479004553), 2⟩],
   [⟨5, (13/42), (87/280), 0, (109779323/5000000000), (18511441581/10000000000), (500000000000000000000/32395022772008098755693), 2⟩],
   (-2530853275677337220880501/3939590401956408754750000)⟩

theorem checked3 : input3.check 16 strip260Cell3 strip260Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip260Box0.domain 16)
  | 0 => some ⟨strip260Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip260Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip260Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip260Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip260Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip260
