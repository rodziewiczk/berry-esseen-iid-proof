module

public import Eighteen.CountPlacement.Strip318

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip318

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (53/140), (319/840), 0, (3404211/2500000000), (20590702777/10000000000), (-6500000000000000000000/16014991046562101390419), 3⟩],
   [⟨6, (53/140), (319/840), (1/2), (205408577/400000000), (20590702777/10000000000), (-23500000000000000000000/144134919419058912513771), 2⟩],
   (-202199796254430453228578254518482256867/399597447246094463675000000000000000000)⟩

theorem checked0 : input0.check 18 strip318Cell0 strip318Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (53/140), (319/840), (-1/2), (-5082789961/10000000000), (20590702777/10000000000), (-23500000000000000000000/144134919419058912513771), 2⟩],
   [⟨7, (53/140), (319/840), 0, (18430739/10000000000), (20590702777/10000000000), (35937500000000000000/450421623277473032031), 2⟩],
   (90761125000/279559761069)⟩

theorem checked1 : input1.check 18 strip318Cell1 strip318Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (53/140), (319/840), 0, (18430739/10000000000), (20590702777/10000000000), (35937500000000000000/450421623277473032031), 2⟩],
   [⟨7, (53/140), (319/840), (1/2), (2508917303/5000000000), (20590702777/10000000000), (48437500000000000000/150140541092491010677), 3⟩],
   (3138388033199641103/3727463480920000000)⟩

theorem checked2 : input2.check 18 strip318Cell2 strip318Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip318Box0.domain 18)
  | 0 => some ⟨strip318Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip318Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip318Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip318Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip318
