module

public import Seventeen.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip243

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (81/280), (61/210), (-1/2), (-2369070147/5000000000), (18718162691/10000000000), (-92000000000000000000000/393081416442235691290659), 2⟩],
   [⟨5, (81/280), (61/210), (-1/4), (-138535321/625000000), (18718162691/10000000000), (-39500000000000000000000/393081416442235691290659), 2⟩],
   (-183931858101975373644084670579242556039/568724547558567728681250000000000000000)⟩

theorem checked4 : input4.check 17 strip243Cell4 strip243Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (81/280), (61/210), (-1/4), (-138535321/625000000), (18718162691/10000000000), (-39500000000000000000000/393081416442235691290659), 2⟩],
   [⟨5, (81/280), (61/210), 0, (338888563/10000000000), (18718162691/10000000000), (812500000000000000000/24567588533057265354729), 2⟩],
   (12846190000000/73088510539167)⟩

theorem checked5 : input5.check 17 strip243Cell5 strip243Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (81/280), (61/210), 0, (338888563/10000000000), (18718162691/10000000000), (812500000000000000000/24567588533057265354729), 2⟩],
   [⟨5, (81/280), (61/210), (1/4), (2882177077/10000000000), (18718162691/10000000000), (4093750000000000000000/24567588533057265354729), 2⟩],
   (1600248804594350393/4568031908697937500)⟩

theorem checked6 : input6.check 17 strip243Cell6 strip243Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip243Box1.domain 17)
  | 4 => some ⟨strip243Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip243Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip243Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip243Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip243
