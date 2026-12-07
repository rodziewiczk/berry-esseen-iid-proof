module

public import Step15.CountPlacement.Strip291

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip291

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(19/16),
   [0],
   [⟨4, (97/280), (73/210), (1/4), (1616710093/5000000000), (3688739991/2000000000), (-67500000000000000000000/129105899679272061113099), 3⟩],
   [⟨4, (97/280), (73/210), (1/2), (295002279/500000000), (3688739991/2000000000), (-50000000000000000000000/129105899679272061113099), 3⟩],
   (-2270797499347056916378705163466645507/2045179709855586706000000000000000000)⟩

theorem checked0 : input0.check 15 strip291Cell0 strip291Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (97/280), (73/210), (-1/2), (-4945781239/10000000000), (3688739991/2000000000), (-50000000000000000000000/129105899679272061113099), 3⟩],
   [⟨5, (97/280), (583/1680), 0, 0, (4609076831/2500000000), (-14375000000000000000000/129054151238319884365369), 2⟩, ⟨5, (583/1680), (73/210), 0, 0, (3688739991/2000000000), (-15000000000000000000000/129105899679272061113099), 2⟩],
   (-96720728574429332541/163614376788446936480)⟩

theorem checked1 : input1.check 15 strip291Cell1 strip291Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip291Box0.domain 15)
  | 0 => some ⟨strip291Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip291Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip291Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip291
