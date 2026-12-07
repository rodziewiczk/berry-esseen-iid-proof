module

public import Step16.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip228

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input27 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨5, (19/70), (1087115181462723/4000000000000000), (-5/8), (-530800847/1000000000), (17795059169/10000000000), (265392741491080000000/17795059172004448764793), 2⟩],
   [⟨5, (19/70), (1087115181462723/4000000000000000), (-1/2), (-778355553/2000000000), (17795059169/10000000000), (1515392741491080000000/17795059172004448764793), 2⟩],
   (383989375000/1077277611369)⟩

theorem checked27 : input27.check 16 strip228Cell27 strip228Box4.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (19/70), (229/840), (-1/2), (-1015258771/2500000000), (8906130529/5000000000), (5800000000000000000000/74811496452018702874113), 2⟩],
   [⟨5, (19/70), (229/840), (-1/4), (-315044267/2500000000), (8906130529/5000000000), (16300000000000000000000/74811496452018702874113), 3⟩],
   (17454062500/18899607217)⟩

theorem checked28 : input28.check 16 strip228Cell28 strip228Box4.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(11/16),
   [2],
   [⟨5, (19/70), (229/840), (-1/4), (-315044267/2500000000), (8906130529/5000000000), (16300000000000000000000/74811496452018702874113), 3⟩],
   [⟨5, (19/70), (229/840), 0, (362700841/2500000000), (8906130529/5000000000), (26800000000000000000000/74811496452018702874113), 3⟩],
   (1605773750000/1077277611369)⟩

theorem checked29 : input29.check 16 strip228Cell29 strip228Box4.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(11/16),
   [],
   [⟨5, (19/70), (229/840), 0, (362700841/2500000000), (8906130529/5000000000), (26800000000000000000000/74811496452018702874113), 3⟩],
   [⟨5, (19/70), (229/840), (1/2), (3212170577/5000000000), (8906130529/5000000000), (47800000000000000000000/74811496452018702874113), 4⟩],
   (67194935312143794379/43091104454760000000)⟩

theorem checked30 : input30.check 16 strip228Cell30 strip228Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip228Box4.domain 16)
  | 27 => some ⟨strip228Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip228Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip228Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip228Cell30, input30.certify checked30⟩
  | _ => none

theorem covers4 : strip228Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip228
