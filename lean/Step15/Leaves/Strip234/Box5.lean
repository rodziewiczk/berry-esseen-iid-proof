module

public import Step15.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip234

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input25 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (39/140), (47/168), (-3/4), (-1339847707/2000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   [⟨5, (39/140), (47/168), (-1/2), (-3735503071/10000000000), (17385130777/10000000000), (132812500000000000000/760599471539512358019), 2⟩],
   (20737500000/29139246097)⟩

theorem checked25 : input25.check 15 strip234Cell25 strip234Box5.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (39/140), (47/168), (-1/2), (-3735503071/10000000000), (17385130777/10000000000), (132812500000000000000/760599471539512358019), 2⟩],
   [⟨5, (39/140), (47/168), 0, (1906900669/10000000000), (17385130777/10000000000), (39062500000000000000/84511052393279150891), 3⟩],
   (94096297836657669/58278492194000000)⟩

theorem checked26 : input26.check 15 strip234Cell26 strip234Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip234Box5.domain 15)
  | 25 => some ⟨strip234Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip234Cell26, input26.certify checked26⟩
  | _ => none

theorem covers5 : strip234Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip234
