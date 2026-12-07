module

public import Step16.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip241

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (241/840), (121/420), (-1/2), (-2184727319/5000000000), (9057513387/5000000000), (-58250000000/95103890553), 4⟩],
   [⟨4, (241/840), (121/420), 0, (249317707/10000000000), (9057513387/5000000000), (-32000000000/95103890553), 2⟩],
   (-10567035829584102091936709786185361/9900696707733303851250000000000000)⟩

theorem checked0 : input0.check 16 strip241Cell0 strip241Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (241/840), (121/420), 0, (249317707/10000000000), (9057513387/5000000000), (-32000000000/95103890553), 2⟩],
   [⟨4, (241/840), (121/420), (1/8), (185341463/1250000000), (9057513387/5000000000), (-25437500000/95103890553), 2⟩],
   (-19435370088400000000/22208621634601763933)⟩

theorem checked1 : input1.check 16 strip241Cell1 strip241Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (241/840), (121/420), (1/8), (185341463/1250000000), (9057513387/5000000000), (-25437500000/95103890553), 2⟩],
   [⟨4, (241/840), (121/420), (3/16), (2108397603/10000000000), (9057513387/5000000000), (-22156250000/95103890553), 2⟩],
   (-22490181786318750000/29042043676017691297)⟩

theorem checked2 : input2.check 16 strip241Cell2 strip241Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (241/840), (121/420), (-13/16), (-7816510781/10000000000), (9057513387/5000000000), (-22156250000/95103890553), 2⟩],
   [⟨5, (241/840), (121/420), (-3/4), (-7163332907/10000000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   (-2093475984460946643030952647/3020372542305839894888000000)⟩

theorem checked3 : input3.check 16 strip241Cell3 strip241Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(63/64),
   [0],
   [⟨4, (4607470430697657/16000000000000000), (121/420), (1/4), (2926783481/10000000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   [⟨4, (4607470430697657/16000000000000000), (121/420), (1/2), (549356493/1000000000), (9057513387/5000000000), (-5750000000/95103890553), 2⟩],
   (-1147569468532422911601312104050382171008120458667529/1642986714298810103359666379215860891272648460187500)⟩

theorem checked4 : input4.check 16 strip241Cell4 strip241Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip241Box0.domain 16)
  | 0 => some ⟨strip241Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip241Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip241Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip241Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip241Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip241Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip241
