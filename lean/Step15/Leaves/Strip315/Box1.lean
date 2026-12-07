module

public import Step15.CountPlacement.Strip315

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip315

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (3/8), (375092689593939/1000000000000000), 0, (25227481/2000000000), (1875092653/1000000000), (-6263903439090850000000/18750926526990267167077), 2⟩],
   [⟨5, (3/8), (375092689593939/1000000000000000), (1/4), (664573949/2500000000), (1875092653/1000000000), (-3763903439090850000000/18750926526990267167077), 2⟩],
   (-244313703864644228207381871589285200000/397984541981959959949944310490288801443)⟩

theorem checked2 : input2.check 15 strip315Cell2 strip315Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(65/64),
   [0],
   [⟨5, (3/8), (79/210), (1/4), (1241024237/5000000000), (4690461083/2500000000), (-1718750000000000000000/8208306895026353317489), 2⟩],
   [⟨5, (3/8), (79/210), (1/2), (158692261/312500000), (4690461083/2500000000), (-625000000000000000000/8208306895026353317489), 2⟩],
   (-269355858510770261598638513427186933/1318557921678848740000000000000000000)⟩

theorem checked3 : input3.check 15 strip315Cell3 strip315Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (3/8), (79/210), (-1/2), (-153807739/312500000), (4690461083/2500000000), (-625000000000000000000/8208306895026353317489), 2⟩],
   [⟨6, (3/8), (79/210), 0, (151407493/5000000000), (4690461083/2500000000), (781250000000000000000/4104153448361451453591), 3⟩],
   (799325124150934361/2269326179062500000)⟩

theorem checked4 : input4.check 15 strip315Cell4 strip315Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip315Box1.domain 15)
  | 2 => some ⟨strip315Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip315Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip315Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip315Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip315
