module

public import Step15.CountPlacement.Strip311

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip311

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨1,
   [(-3/8), (4399/4096)],
   [⟨5, (311/840), (89/240), 0, 0, (18707590929/10000000000), (-1875000000000000000000/6235863642080318139283), 2⟩, ⟨5, (89/240), (13/35), 0, 0, (18713740451/10000000000), (-40000000000000000000000/130996183144386433247143), 2⟩],
   [⟨5, (311/840), (13/35), (1/4), (2457223957/10000000000), (18713740451/10000000000), (-22500000000000000000000/130996183144386433247143), 2⟩],
   (-448307634691938839533705701344023064667/900119979319018269181000000000000000000)⟩

theorem checked2 : input2.check 15 strip311Cell2 strip311Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨1,
   [0],
   [⟨5, (311/840), (13/35), (1/4), (2457223957/10000000000), (18713740451/10000000000), (-22500000000000000000000/130996183144386433247143), 2⟩],
   [⟨5, (311/840), (13/35), (1/2), (5040989029/10000000000), (18713740451/10000000000), (-5000000000000000000000/130996183144386433247143), 2⟩],
   (-79566767511328125000/900119979319018269181)⟩

theorem checked3 : input3.check 15 strip311Cell3 strip311Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (311/840), (13/35), (-1/2), (-606909197/1250000000), (18713740451/10000000000), (-5000000000000000000000/130996183144386433247143), 2⟩],
   [⟨6, (311/840), (13/35), 0, (411077319/10000000000), (18713740451/10000000000), (2441406250000000000/10660496677370698221), 3⟩],
   (3464810825450526531/9831809265265000000)⟩

theorem checked4 : input4.check 15 strip311Cell4 strip311Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip311Box1.domain 15)
  | 2 => some ⟨strip311Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip311Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip311Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip311Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip311
