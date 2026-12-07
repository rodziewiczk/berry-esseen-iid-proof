module

public import Step15.CountPlacement.Strip331

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip331

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (331/840), (83/210), (-1/2), (-1268991819/2500000000), (3787016847/2000000000), (-15000000000000000000000/66272794812380862528487), 2⟩],
   [⟨6, (331/840), (221/560), 0, 0, (18930129653/10000000000), (976562500000000000/23005365901632353701), 2⟩, ⟨6, (221/560), (83/210), 0, 0, (3787016847/2000000000), (156250000000000000000/4142049676622088487641), 2⟩],
   (3590550000000/23521842284537)⟩

theorem checked2 : input2.check 15 strip331Cell2 strip331Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (331/840), (221/560), 0, 0, (18930129653/10000000000), (976562500000000000/23005365901632353701), 2⟩, ⟨6, (221/560), (83/210), 0, 0, (3787016847/2000000000), (156250000000000000000/4142049676622088487641), 2⟩],
   [⟨6, (331/840), (83/210), (1/2), (2503497251/5000000000), (3787016847/2000000000), (1250000000000000000000/4142049676622088487641), 3⟩],
   (25523604984552740541/73505757139178125000)⟩

theorem checked3 : input3.check 15 strip331Cell3 strip331Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip331Box1.domain 15)
  | 2 => some ⟨strip331Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip331Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip331Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip331
