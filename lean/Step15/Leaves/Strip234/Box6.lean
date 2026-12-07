module

public import Step15.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip234

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input27 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (39/140), (47/168), (-3/4), (-1339847707/2000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   [⟨5, (39/140), (47/168), (-1/2), (-3735503071/10000000000), (17385130777/10000000000), (132812500000000000000/760599471539512358019), 2⟩],
   (20737500000/29139246097)⟩

theorem checked27 : input27.check 15 strip234Cell27 strip234Box6.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (39/140), (47/168), (-1/2), (-3735503071/10000000000), (17385130777/10000000000), (132812500000000000000/760599471539512358019), 2⟩],
   [⟨5, (39/140), (47/168), 0, (1906900669/10000000000), (17385130777/10000000000), (39062500000000000000/84511052393279150891), 3⟩],
   (941399912451182429/582784921940000000)⟩

theorem checked28 : input28.check 15 strip234Cell28 strip234Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip234Box6.domain 15)
  | 27 => some ⟨strip234Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip234Cell28, input28.certify checked28⟩
  | _ => none

theorem covers6 : strip234Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip234
