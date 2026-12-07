module

public import Eighteen.CountPlacement.Strip306

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip306

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (51/140), (307/840), (-1/2), (-243166851/500000000), (20431006349/10000000000), (-37750000000000000000000/71508522212371293619437), 3⟩],
   [⟨6, (51/140), (613/1680), 0, 0, (10211967457/5000000000), (-106000000000000000000/381246785029574249751), 2⟩, ⟨6, (613/1680), (307/840), 0, 0, (20431006349/10000000000), (-2250000000000000000000/7945391356930143735493), 2⟩],
   (-374013472683142995583354580162026131/412787109287784546250000000000000000)⟩

theorem checked0 : input0.check 18 strip306Cell0 strip306Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [(-1/4), (10753/8192)],
   [⟨6, (51/140), (613/1680), 0, 0, (10211967457/5000000000), (-106000000000000000000/381246785029574249751), 2⟩, ⟨6, (613/1680), (307/840), 0, 0, (20431006349/10000000000), (-2250000000000000000000/7945391356930143735493), 2⟩],
   [⟨6, (51/140), (307/840), (1/2), (623204099/1250000000), (20431006349/10000000000), (-2750000000000000000000/71508522212371293619437), 2⟩],
   (-405552430500000000/4292985936592959281)⟩

theorem checked1 : input1.check 18 strip306Cell1 strip306Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (51/140), (307/840), (-1/2), (-4924756161/10000000000), (20431006349/10000000000), (-2750000000000000000000/71508522212371293619437), 2⟩],
   [⟨7, (51/140), (307/840), 0, (3770053/125000000), (20431006349/10000000000), (368750000000000000000/1787713055680934768617), 3⟩],
   (4328607500000/5460749404587)⟩

theorem checked2 : input2.check 18 strip306Cell2 strip306Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (51/140), (307/840), 0, (3770053/125000000), (20431006349/10000000000), (368750000000000000000/1787713055680934768617), 3⟩],
   [⟨7, (51/140), (307/840), (1/2), (2630776483/5000000000), (20431006349/10000000000), (806250000000000000000/1787713055680934768617), 3⟩],
   (16640726339521408033/18202498015290000000)⟩

theorem checked3 : input3.check 18 strip306Cell3 strip306Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip306Box0.domain 18)
  | 0 => some ⟨strip306Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip306Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip306Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip306Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip306Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip306
