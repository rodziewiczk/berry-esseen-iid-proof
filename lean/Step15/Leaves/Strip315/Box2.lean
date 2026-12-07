module

public import Step15.CountPlacement.Strip315

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip315

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (3/8), (79/210), (-1/2), (-153807739/312500000), (4690461083/2500000000), (-625000000000000000000/8208306895026353317489), 2⟩],
   [⟨6, (3/8), (79/210), 0, (151407493/5000000000), (4690461083/2500000000), (781250000000000000000/4104153448361451453591), 3⟩],
   (1595800000/2420614591)⟩

theorem checked5 : input5.check 15 strip315Cell5 strip315Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (3/8), (79/210), 0, (151407493/5000000000), (4690461083/2500000000), (781250000000000000000/4104153448361451453591), 3⟩],
   [⟨6, (3/8), (79/210), (1/2), (210473719/400000000), (4690461083/2500000000), (625000000000000000000/1368051149453817151197), 3⟩],
   (960751530046905323/1134663089531250000)⟩

theorem checked6 : input6.check 15 strip315Cell6 strip315Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip315Box2.domain 15)
  | 5 => some ⟨strip315Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip315Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip315Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip315
