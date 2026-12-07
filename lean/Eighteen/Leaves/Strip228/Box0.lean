module

public import Eighteen.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip228

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (19/70), (229/840), 0, (56768221/1000000000), (9446377937/5000000000), (-3968750000000000000000/8265580693756186121307), 3⟩],
   [⟨4, (19/70), (229/840), (1/4), (3023081731/10000000000), (9446377937/5000000000), (-2875000000000000000000/8265580693756186121307), 3⟩],
   (-1327740412507052478623051870591220396337/1066655205582538149240000000000000000000)⟩

theorem checked0 : input0.check 18 strip228Cell0 strip228Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨4, (19/70), (229/840), (1/4), (3023081731/10000000000), (9446377937/5000000000), (-2875000000000000000000/8265580693756186121307), 3⟩],
   [⟨4, (19/70), (229/840), (1/2), (139849091/250000000), (9446377937/5000000000), (-31250000000000000000/145010187609757651251), 2⟩],
   (-6863044608000000000/8888793379854484577)⟩

theorem checked1 : input1.check 18 strip228Cell1 strip228Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (19/70), (229/840), (-1/2), (-4637365683/10000000000), (9446377937/5000000000), (-31250000000000000000/145010187609757651251), 2⟩],
   [⟨5, (19/70), (229/840), 0, (115469417/2500000000), (9446377937/5000000000), (16250000000000000000/330623227824571585519), 2⟩],
   (-5107013125016934259527/7197403546440878200000)⟩

theorem checked2 : input2.check 18 strip228Cell2 strip228Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip228Box0.domain 18)
  | 0 => some ⟨strip228Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip228Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip228Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip228Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip228
