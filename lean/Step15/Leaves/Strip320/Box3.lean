module

public import Step15.CountPlacement.Strip320

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip320

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (8/21), (107/280), (-1/2), (-2494254967/5000000000), (9409629919/5000000000), (-3250000000000000000000/26346963767585540034151), 2⟩],
   [⟨6, (8/21), (107/280), 0, (92681493/5000000000), (9409629919/5000000000), (48828125000000000000/343059424127793222339), 2⟩],
   (1570865625/3156535889)⟩

theorem checked9 : input9.check 15 strip320Cell9 strip320Box3.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (8/21), (107/280), 0, (92681493/5000000000), (9409629919/5000000000), (48828125000000000000/343059424127793222339), 2⟩],
   [⟨6, (8/21), (107/280), (1/2), (2580819279/5000000000), (9409629919/5000000000), (419921875000000000000/1029178272383379667017), 3⟩],
   (1653189588389888982279/2020182968960000000000)⟩

theorem checked10 : input10.check 15 strip320Cell10 strip320Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip320Box3.domain 15)
  | 9 => some ⟨strip320Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip320Cell10, input10.certify checked10⟩
  | _ => none

theorem covers3 : strip320Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip320
