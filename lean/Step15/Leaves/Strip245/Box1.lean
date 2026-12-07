module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), (-1/2), (-2293066569/5000000000), (3524983717/2000000000), (-6250000000000000000000/12337443008058796518009), 3⟩],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   (-48749859005875785142868351487829077/73026647495798262500000000000000000)⟩

theorem checked3 : input3.check 15 strip245Cell3 strip245Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   [⟨4, (7/24), (41/140), (1/8), (709562383/5000000000), (3524983717/2000000000), (-625000000000000000000/4112481002686265506003), 2⟩],
   (-99757985967452090277/146053294991596525000)⟩

theorem checked4 : input4.check 15 strip245Cell4 strip245Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip245Box1.domain 15)
  | 3 => some ⟨strip245Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip245Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip245Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
