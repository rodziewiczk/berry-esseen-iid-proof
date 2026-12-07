module

public import Step15.CountPlacement.Strip263

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip263

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input43 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (263/840), (11/35), (-1/4), (-421968949/2000000000), (3595916051/2000000000), (3906250000000000000/196651659040745019489), 2⟩],
   [⟨5, (263/840), (11/35), 0, (502013157/10000000000), (3595916051/2000000000), (31250000000000000000/196651659040745019489), 2⟩],
   (85455090000000/140749886068243)⟩

theorem checked43 : input43.check 15 strip263Cell43 strip263Box4.domain := by decide +kernel

def input44 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (263/840), (11/35), 0, (502013157/10000000000), (3595916051/2000000000), (31250000000000000000/196651659040745019489), 2⟩],
   [⟨5, (263/840), (11/35), (1/4), (1526761773/5000000000), (3595916051/2000000000), (19531250000000000000/65550553013581673163), 3⟩],
   (155829870000000/140749886068243)⟩

theorem checked44 : input44.check 15 strip263Cell44 strip263Box4.domain := by decide +kernel

def input45 : CountLeafInput :=
  ⟨(49/64),
   [(1/8)],
   [⟨5, (263/840), (11/35), (1/4), (1526761773/5000000000), (3595916051/2000000000), (19531250000000000000/65550553013581673163), 3⟩],
   [⟨5, (263/840), (11/35), (1/2), (275082409/500000000), (3595916051/2000000000), (85937500000000000000/196651659040745019489), 3⟩],
   (53021886426764374833/35187471517060750000)⟩

theorem checked45 : input45.check 15 strip263Cell45 strip263Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip263Box4.domain 15)
  | 43 => some ⟨strip263Cell43, input43.certify checked43⟩
  | 44 => some ⟨strip263Cell44, input44.certify checked44⟩
  | 45 => some ⟨strip263Cell45, input45.certify checked45⟩
  | _ => none

theorem covers4 : strip263Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip263
