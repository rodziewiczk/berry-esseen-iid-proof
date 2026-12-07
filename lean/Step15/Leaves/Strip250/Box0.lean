module

public import Step15.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip250

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (25/84), (251/840), (-1/2), (-4544248677/10000000000), (4432011313/2500000000), (-68750000000000000000000/124096316751682875581849), 3⟩],
   [⟨4, (25/84), (251/840), 0, (15518323/1000000000), (4432011313/2500000000), (-33750000000000000000000/124096316751682875581849), 2⟩],
   (-4514700494502826022448201169959221149047/5683220345388243480625000000000000000000)⟩

theorem checked0 : input0.check 15 strip250Cell0 strip250Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (25/84), (251/840), 0, (15518323/1000000000), (4432011313/2500000000), (-33750000000000000000000/124096316751682875581849), 2⟩],
   [⟨4, (25/84), (251/840), (1/16), (193651017/2500000000), (4432011313/2500000000), (-29375000000000000000000/124096316751682875581849), 2⟩],
   (-6693251380593750000/9093152552621189569)⟩

theorem checked1 : input1.check 15 strip250Cell1 strip250Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (25/84), (167/560), (1/16), (869734407/10000000000), (8858947289/5000000000), (-7187500000000000000000/31006315506773635515473), 2⟩],
   [⟨4, (25/84), (167/560), (1/8), (1495368883/10000000000), (8858947289/5000000000), (-6093750000000000000000/31006315506773635515473), 2⟩],
   (-60131340779932110098053/90063908869005296875000)⟩

theorem checked2 : input2.check 15 strip250Cell2 strip250Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (167/560), (251/840), (1/16), (868960329/10000000000), (4432011313/2500000000), (-29375000000000000000000/124096316751682875581849), 2⟩],
   [⟨4, (167/560), (251/840), (1/8), (93400327/625000000), (4432011313/2500000000), (-25000000000000000000000/124096316751682875581849), 2⟩],
   (-2806038815427933921886547/4214637677832495004258750)⟩

theorem checked3 : input3.check 15 strip250Cell3 strip250Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip250Box0.domain 15)
  | 0 => some ⟨strip250Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip250Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip250Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip250Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip250Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip250
