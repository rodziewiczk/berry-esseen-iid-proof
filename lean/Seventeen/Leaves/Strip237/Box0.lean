module

public import Seventeen.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip237

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (79/280), (17/60), 0, (421701853/10000000000), (18579409153/10000000000), (-3500000000000000000000/7962603921425504103423), 3⟩],
   [⟨4, (79/280), (17/60), (1/8), (820336581/5000000000), (18579409153/10000000000), (-20750000000000000000000/55738227449978528723961), 3⟩],
   (-2165361703198630709399060344462827657/1745919682101119018593750000000000000)⟩

theorem checked0 : input0.check 17 strip237Cell0 strip237Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (79/280), (17/60), (1/8), (820336581/5000000000), (18579409153/10000000000), (-20750000000000000000000/55738227449978528723961), 3⟩],
   [⟨4, (79/280), (17/60), (3/16), (35344561/156250000), (18579409153/10000000000), (-18875000000000000000000/55738227449978528723961), 2⟩],
   (-12814300484521250000/11173885965447161719)⟩

theorem checked1 : input1.check 17 strip237Cell1 strip237Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (79/280), (17/60), (-13/16), (-973300613/1250000000), (18579409153/10000000000), (-18875000000000000000000/55738227449978528723961), 2⟩],
   [⟨5, (79/280), (17/60), (-3/4), (-112052677/156250000), (18579409153/10000000000), (-17000000000000000000000/55738227449978528723961), 2⟩],
   (-11647190398224375000/11173885965447161719)⟩

theorem checked2 : input2.check 17 strip237Cell2 strip237Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (79/280), (17/60), (-3/4), (-112052677/156250000), (18579409153/10000000000), (-17000000000000000000000/55738227449978528723961), 2⟩],
   [⟨5, (79/280), (17/60), (-1/2), (-4654353849/10000000000), (18579409153/10000000000), (-500000000000000000000/2933590918419922564419), 2⟩],
   (-1064368786242047950543143/1596269423635308817000000)⟩

theorem checked3 : input3.check 17 strip237Cell3 strip237Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip237Box0.domain 17)
  | 0 => some ⟨strip237Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip237Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip237Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip237Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip237Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip237
