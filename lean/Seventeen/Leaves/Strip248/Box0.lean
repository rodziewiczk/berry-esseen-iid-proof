module

public import Seventeen.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip248

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨4, (31/105), (83/280), (1/4), (3084583467/10000000000), (18829491361/10000000000), (-6906250000000000000000/16475804939586688898433), 3⟩],
   [⟨4, (31/105), (83/280), (1/2), (1136814441/2000000000), (18829491361/10000000000), (-4718750000000000000000/16475804939586688898433), 2⟩],
   (-595451952577585048744689794699716697/636638605150592820000000000000000000)⟩

theorem checked0 : input0.check 17 strip248Cell0 strip248Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (31/105), (83/280), (-1/2), (-956433967/2000000000), (18829491361/10000000000), (-4718750000000000000000/16475804939586688898433), 2⟩],
   [⟨5, (31/105), (83/280), 0, (45523737/2000000000), (18829491361/10000000000), (-31250000000000000000/1497800449053335354403), 2⟩],
   (-443885904156839981728801/679081178827299008000000)⟩

theorem checked1 : input1.check 17 strip248Cell1 strip248Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip248Box0.domain 17)
  | 0 => some ⟨strip248Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip248Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip248Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip248
