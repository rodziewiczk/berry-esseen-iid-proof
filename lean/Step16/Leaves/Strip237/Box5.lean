module

public import Step16.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip237

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (79/280), (17/60), (-1/2), (-2198749653/5000000000), (18024674447/10000000000), (-250000000/13518505833), 2⟩],
   [⟨5, (79/280), (17/60), (-1/4), (-6748539/40000000), (18024674447/10000000000), (1625000000000000000000/13518505836003379626459), 2⟩],
   (14140000000/27411680453)⟩

theorem checked21 : input21.check 16 strip237Cell21 strip237Box5.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (79/280), (17/60), (-1/4), (-6748539/40000000), (18024674447/10000000000), (1625000000000000000000/13518505836003379626459), 2⟩],
   [⟨5, (79/280), (17/60), 0, (48787799/500000000), (18024674447/10000000000), (3500000000000000000000/13518505836003379626459), 3⟩],
   (961520000000/904585454949)⟩

theorem checked22 : input22.check 16 strip237Cell22 strip237Box5.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (79/280), (17/60), 0, (48787799/500000000), (18024674447/10000000000), (3500000000000000000000/13518505836003379626459), 3⟩],
   [⟨5, (79/280), (17/60), (1/2), (5967506331/10000000000), (18024674447/10000000000), (7250000000000000000000/13518505836003379626459), 4⟩],
   (859465863684757679/565365909343125000)⟩

theorem checked23 : input23.check 16 strip237Cell23 strip237Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip237Box5.domain 16)
  | 21 => some ⟨strip237Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip237Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip237Cell23, input23.certify checked23⟩
  | _ => none

theorem covers5 : strip237Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step16.Leaves.Strip237
