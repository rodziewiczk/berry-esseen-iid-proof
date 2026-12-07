module

public import Step15.CountPlacement.Strip300

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip300

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(79/64),
   [2],
   [⟨4, (5/14), (43/120), 0, (1052230737/10000000000), (18571371337/10000000000), (-62500000000000000000/84415324253877038201), 4⟩],
   [⟨4, (5/14), (43/120), (1/2), (6237392143/10000000000), (18571371337/10000000000), (-437500000000000000000/928568566792647420211), 3⟩],
   (-7963493346150414098391421493972211/6547114956681359375000000000000000)⟩

theorem checked2 : input2.check 15 strip300Cell2 strip300Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [(7/4)],
   [⟨5, (5/14), (43/120), (-1/2), (-2452987839/5000000000), (18571371337/10000000000), (-437500000000000000000/928568566792647420211), 3⟩],
   [⟨5, (5/14), (601/1680), 0, 0, (2320568107/1250000000), (-2562500000000000000000/12995181397895730185663), 2⟩, ⟨5, (601/1680), (43/120), 0, 0, (18571371337/10000000000), (-187500000000000000000/928568566792647420211), 2⟩],
   (-769624150465780422551/1436624081923224000000)⟩

theorem checked3 : input3.check 15 strip300Cell3 strip300Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (1789255899137487/5000000000000000), (43/120), 0, (26029551/10000000000), (18571371337/10000000000), (-187500000000000000000/928568566792647420211), 2⟩],
   [⟨5, (1789255899137487/5000000000000000), (43/120), (1/4), (2557219383/10000000000), (18571371337/10000000000), (-62500000000000000000/928568566792647420211), 2⟩],
   (-676782037681135190588197641039399651776024942757/1146274937015785438233750606262548556903718770000)⟩

theorem checked4 : input4.check 15 strip300Cell4 strip300Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip300Box1.domain 15)
  | 2 => some ⟨strip300Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip300Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip300Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip300Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip300
