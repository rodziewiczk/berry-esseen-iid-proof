module

public import Step16.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip256

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (32/105), (257/840), 0, (406054931/10000000000), (460809637/250000000), (-47000000000/96770023749), 3⟩],
   [⟨4, (32/105), (257/840), (1/8), (16259841/100000000), (460809637/250000000), (-40437500000/96770023749), 3⟩],
   (-85626412648873928077337826950932459203/66457026956580496384000000000000000000)⟩

theorem checked0 : input0.check 16 strip256Cell0 strip256Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (32/105), (171/560), (1/8), (1724932457/10000000000), (921117057/500000000), (-3328125000/8059774247), 3⟩],
   [⟨4, (32/105), (171/560), (3/16), (1174954951/5000000000), (921117057/500000000), (-3054687500/8059774247), 3⟩],
   (-460231064995228515625/387064855438468696448)⟩

theorem checked1 : input1.check 16 strip256Cell1 strip256Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (171/560), (257/840), (1/8), (10830763/62500000), (460809637/250000000), (-40437500000/96770023749), 3⟩],
   [⟨4, (171/560), (257/840), (3/16), (2357871967/10000000000), (460809637/250000000), (-37156250000/96770023749), 3⟩],
   (-71018250294256250000/59137614727696624023)⟩

theorem checked2 : input2.check 16 strip256Cell2 strip256Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (32/105), (257/840), (-13/16), (-7861907859/10000000000), (460809637/250000000), (-37156250000/96770023749), 3⟩],
   [⟨5, (32/105), (257/840), (-3/4), (-7261583033/10000000000), (460809637/250000000), (-33875000000/96770023749), 2⟩],
   (-36318297920410546875/33228513478290248192)⟩

theorem checked3 : input3.check 16 strip256Cell3 strip256Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (32/105), (257/840), (-3/4), (-7261583033/10000000000), (460809637/250000000), (-33875000000/96770023749), 2⟩],
   [⟨5, (32/105), (257/840), (-1/2), (-4794924297/10000000000), (460809637/250000000), (-20750000000/96770023749), 2⟩],
   (-691013082610546875/1038391046196570256)⟩

theorem checked4 : input4.check 16 strip256Cell4 strip256Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (32/105), (257/840), (-1/2), (-4794924297/10000000000), (460809637/250000000), (-20750000000/96770023749), 2⟩],
   [⟨5, (32/105), (257/840), 0, (12431607/400000000), (460809637/250000000), (2200000000000000000000/38708009508009677002377), 2⟩],
   (-10883604278653853580385209/16614256739145124096000000)⟩

theorem checked5 : input5.check 16 strip256Cell5 strip256Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip256Box0.domain 16)
  | 0 => some ⟨strip256Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip256Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip256Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip256Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip256Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip256Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip256Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip256
