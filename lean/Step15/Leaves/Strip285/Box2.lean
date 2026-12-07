module

public import Step15.CountPlacement.Strip285

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip285

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input29 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (19/56), (143/420), 0, (12831/5000000), (573527523/312500000), (-7500000000000000000000/128470165133082800816621), 2⟩],
   [⟨5, (19/56), (143/420), (1/2), (1268088111/2500000000), (573527523/312500000), (85937500000000000000/401469266125708922169), 3⟩],
   (160577375000/208029525163)⟩

theorem checked29 : input29.check 15 strip285Cell29 strip285Box2.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (19/56), (143/420), (-1/2), (-2036678309/5000000000), (573527523/312500000), (85937500000000000000/401469266125708922169), 3⟩],
   [⟨6, (19/56), (143/420), 0, (46379513/312500000), (573527523/312500000), (195312500000000000000/401469266125708922169), 3⟩],
   (27811285759075646737/26003690645375000000)⟩

theorem checked30 : input30.check 15 strip285Cell30 strip285Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip285Box2.domain 15)
  | 29 => some ⟨strip285Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip285Cell30, input30.certify checked30⟩
  | _ => none

theorem covers2 : strip285Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip285
