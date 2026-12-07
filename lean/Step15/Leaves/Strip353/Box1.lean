module

public import Step15.CountPlacement.Strip353

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip353

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨7, (353/840), (59/140), (-1/2), (-2352196193/5000000000), (9562162359/5000000000), (39062500000000000000/418344603261230292003), 2⟩],
   [⟨7, (353/840), (59/140), 0, (629314459/10000000000), (9562162359/5000000000), (7812500000000000000/22018137013748962737), 3⟩],
   (551552001169508703/848547608465866000)⟩

theorem checked3 : input3.check 15 strip353Cell3 strip353Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip353Box1.domain 15)
  | 3 => some ⟨strip353Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip353Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip353
