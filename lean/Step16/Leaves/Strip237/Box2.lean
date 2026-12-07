module

public import Step16.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip237

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (17/60), 0, (239449191/10000000000), (18024674447/10000000000), (-4000000000/13518505833), 2⟩],
   [⟨4, (79/280), (17/60), (1/4), (42728803/156250000), (18024674447/10000000000), (-2125000000/13518505833), 2⟩],
   (-6373095382578798274245004051365432689/12090833457292412921875000000000000000)⟩

theorem checked7 : input7.check 16 strip237Cell7 strip237Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(61/64),
   [0],
   [⟨4, (79/280), (17/60), (1/4), (42728803/156250000), (18024674447/10000000000), (-2125000000/13518505833), 2⟩],
   [⟨4, (79/280), (17/60), (1/2), (5284746923/10000000000), (18024674447/10000000000), (-250000000/13518505833), 2⟩],
   (-600605233840000000/20892960214201289529)⟩

theorem checked8 : input8.check 16 strip237Cell8 strip237Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (79/280), (17/60), (-1/2), (-2198749653/5000000000), (18024674447/10000000000), (-250000000/13518505833), 2⟩],
   [⟨5, (79/280), (17/60), 0, (48787799/500000000), (18024674447/10000000000), (3500000000000000000000/13518505836003379626459), 3⟩],
   (11777148110521143/34264600566250000)⟩

theorem checked9 : input9.check 16 strip237Cell9 strip237Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip237Box2.domain 16)
  | 7 => some ⟨strip237Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip237Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip237Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip237Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip237
