module

public import Step16.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip261

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨5, (87/280), (131/420), (-1/2), (-4842305981/10000000000), (18530846993/10000000000), (-6437500000/24321736677), 2⟩],
   [⟨5, (87/280), (131/420), (-1/4), (-1171812063/5000000000), (18530846993/10000000000), (-3156250000/24321736677), 2⟩],
   (-4275515082617529154708913442830011430583/10701373830822990511240000000000000000000)⟩

theorem checked3 : input3.check 16 strip261Cell3 strip261Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (87/280), (131/420), (-1/4), (-1171812063/5000000000), (18530846993/10000000000), (-3156250000/24321736677), 2⟩],
   [⟨5, (87/280), (131/420), 0, (199099777/10000000000), (18530846993/10000000000), (2000000000000000000000/389147786916097286946729), 2⟩],
   (893648000000/15541280778489)⟩

theorem checked4 : input4.check 16 strip261Cell4 strip261Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (87/280), (131/420), 0, (199099777/10000000000), (18530846993/10000000000), (2000000000000000000000/389147786916097286946729), 2⟩],
   [⟨5, (87/280), (131/420), (1/8), (1472567191/10000000000), (18530846993/10000000000), (28250000000000000000000/389147786916097286946729), 2⟩],
   (4803358000000/15541280778489)⟩

theorem checked5 : input5.check 16 strip261Cell5 strip261Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (87/280), (131/420), (1/8), (1472567191/10000000000), (18530846993/10000000000), (28250000000000000000000/389147786916097286946729), 2⟩],
   [⟨5, (87/280), (131/420), (3/16), (210732767/1000000000), (18530846993/10000000000), (41375000000000000000000/389147786916097286946729), 2⟩],
   (67915363301689841399/194266009731112500000)⟩

theorem checked6 : input6.check 16 strip261Cell6 strip261Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip261Box1.domain 16)
  | 3 => some ⟨strip261Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip261Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip261Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip261Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip261Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip261
