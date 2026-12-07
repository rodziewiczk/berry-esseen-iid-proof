module

public import Eighteen.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip253

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (253/840), (127/420), (-1/2), (-4688318013/10000000000), (9742998533/5000000000), (-11000000000000000000000/22733663241108150252747), 3⟩],
   [⟨5, (253/840), (127/420), 0, (43240291/5000000000), (9742998533/5000000000), (-15500000000000000000000/68200989723324450758241), 2⟩],
   (-24805752013365358335613242363623191789521/34289508668604366770807500000000000000000)⟩

theorem checked0 : input0.check 18 strip253Cell0 strip253Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (253/840), (169/560), 0, (198665513/10000000000), (19475111669/10000000000), (-2750000000000000000000/12393252878008364587323), 2⟩],
   [⟨5, (253/840), (169/560), (1/16), (821454193/10000000000), (19475111669/10000000000), (-2875000000000000000000/15147309073121334495617), 2⟩],
   (-1108717756287750000000/1659877496376823116683)⟩

theorem checked1 : input1.check 18 strip253Cell1 strip253Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (169/560), (127/420), 0, (98715897/5000000000), (9742998533/5000000000), (-15500000000000000000000/68200989723324450758241), 2⟩],
   [⟨5, (169/560), (127/420), (1/16), (409962357/5000000000), (9742998533/5000000000), (-4437500000000000000000/22733663241108150252747), 2⟩],
   (-182006925108750000000/265337270383743549589)⟩

theorem checked2 : input2.check 18 strip253Cell2 strip253Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (253/840), (169/560), (1/16), (821454193/10000000000), (19475111669/10000000000), (-2875000000000000000000/15147309073121334495617), 2⟩],
   [⟨5, (253/840), (169/560), (1/8), (1448047647/10000000000), (19475111669/10000000000), (-21500000000000000000000/136325781658092010460553), 2⟩],
   (-585463750092588432184119/902107334987403867762500)⟩

theorem checked3 : input3.check 18 strip253Cell3 strip253Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (169/560), (127/420), (1/16), (409962357/5000000000), (9742998533/5000000000), (-4437500000000000000000/22733663241108150252747), 2⟩],
   [⟨5, (169/560), (127/420), (1/8), (723163397/5000000000), (9742998533/5000000000), (-11125000000000000000000/68200989723324450758241), 2⟩],
   (-151929973319627628581841/234721431493311601559500)⟩

theorem checked4 : input4.check 18 strip253Cell4 strip253Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip253Box0.domain 18)
  | 0 => some ⟨strip253Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip253Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip253Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip253Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip253Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip253Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip253
