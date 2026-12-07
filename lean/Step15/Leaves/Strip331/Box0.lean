module

public import Step15.CountPlacement.Strip331

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip331

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨5, (331/840), (83/210), 0, (40350269/2500000000), (3787016847/2000000000), (-32500000000000000000000/66272794812380862528487), 3⟩],
   [⟨5, (331/840), (83/210), (1/2), (1334196817/2500000000), (3787016847/2000000000), (-15000000000000000000000/66272794812380862528487), 2⟩],
   (-66164297360365346188400151968110257/101483536390566861292000000000000000)⟩

theorem checked0 : input0.check 15 strip331Cell0 strip331Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (331/840), (83/210), (-1/2), (-1268991819/2500000000), (3787016847/2000000000), (-15000000000000000000000/66272794812380862528487), 2⟩],
   [⟨6, (331/840), (221/560), 0, 0, (18930129653/10000000000), (976562500000000000/23005365901632353701), 2⟩, ⟨6, (221/560), (83/210), 0, 0, (3787016847/2000000000), (156250000000000000000/4142049676622088487641), 2⟩],
   (-3066246690470130043673811/5074176819528343064600000)⟩

theorem checked1 : input1.check 15 strip331Cell1 strip331Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip331Box0.domain 15)
  | 0 => some ⟨strip331Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip331Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip331Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip331
