module

public import Step15.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip234

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), (-1/2), (-2308144803/5000000000), (17385130777/10000000000), (-6093750000000000000000/15211989427397459013667), 3⟩],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   (-39384418020973202135960693936708499/110377706475779078832031250000000000)⟩

theorem checked9 : input9.check 15 strip234Cell9 strip234Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), (1/4), (560802641/2000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   (13825000000/87417738291)⟩

theorem checked10 : input10.check 15 strip234Cell10 strip234Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨4, (39/140), (47/168), (1/4), (560802641/2000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   [⟨4, (39/140), (47/168), (1/2), (2660860577/5000000000), (17385130777/10000000000), (132812500000000000000/760599471539512358019), 2⟩],
   (42876862928274179/109272172863750000)⟩

theorem checked11 : input11.check 15 strip234Cell11 strip234Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip234Box2.domain 15)
  | 9 => some ⟨strip234Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip234Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip234Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip234Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip234
