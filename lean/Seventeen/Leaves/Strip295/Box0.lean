module

public import Seventeen.CountPlacement.Strip295

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip295

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [(-1/4), (10431/8192)],
   [⟨5, (59/168), (37/105), 0, (269675191/10000000000), (615517637/312500000), (-208000000000000000000000/413627851982386498216221), 3⟩],
   [⟨5, (59/168), (37/105), (1/4), (69196971/250000000), (615517637/312500000), (-155500000000000000000000/413627851982386498216221), 3⟩],
   (-60105883323698779565527625025072297/52013744024854560312500000000000000)⟩

theorem checked0 : input0.check 17 strip295Cell0 strip295Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(35/32),
   [0],
   [⟨5, (59/168), (37/105), (1/4), (69196971/250000000), (615517637/312500000), (-155500000000000000000000/413627851982386498216221), 3⟩],
   [⟨5, (59/168), (37/105), (1/2), (269400527/500000000), (615517637/312500000), (-103000000000000000000000/413627851982386498216221), 2⟩],
   (-126402511410000000/166443980879534593)⟩

theorem checked1 : input1.check 17 strip295Cell1 strip295Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (59/168), (37/105), (-1/2), (-627867427/1250000000), (615517637/312500000), (-103000000000000000000000/413627851982386498216221), 2⟩],
   [⟨6, (59/168), (37/105), 0, (1182461/1000000000), (615517637/312500000), (500000000000000000000/103406963017268008960953), 2⟩],
   (104724375000/1918617935363)⟩

theorem checked2 : input2.check 17 strip295Cell2 strip295Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (59/168), (37/105), 0, (1182461/1000000000), (615517637/312500000), (500000000000000000000/103406963017268008960953), 2⟩],
   [⟨6, (59/168), (37/105), (1/4), (1273435751/5000000000), (615517637/312500000), (13625000000000000000000/103406963017268008960953), 2⟩],
   (984409125000/1918617935363)⟩

theorem checked3 : input3.check 17 strip295Cell3 strip295Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨6, (59/168), (37/105), (1/4), (1273435751/5000000000), (615517637/312500000), (13625000000000000000000/103406963017268008960953), 2⟩],
   [⟨6, (59/168), (37/105), (1/2), (2519965567/5000000000), (615517637/312500000), (26750000000000000000000/103406963017268008960953), 3⟩],
   (1864093875000/1918617935363)⟩

theorem checked4 : input4.check 17 strip295Cell4 strip295Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨7, (59/168), (37/105), (-1/2), (-4074172767/10000000000), (615517637/312500000), (26750000000000000000000/103406963017268008960953), 3⟩],
   [⟨7, (59/168), (37/105), 0, (11649407/80000000), (615517637/312500000), (53000000000000000000000/103406963017268008960953), 4⟩],
   (203691974435775190323/191861793536300000000)⟩

theorem checked5 : input5.check 17 strip295Cell5 strip295Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip295Box0.domain 17)
  | 0 => some ⟨strip295Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip295Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip295Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip295Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip295Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip295Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip295Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip295
