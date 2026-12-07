module

public import Step16.CountPlacement.Strip309

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip309

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (103/280), (31/84), 0, (10087627/2500000000), (4825468619/2500000000), (20000000000000000000000/405339363996101334840999), 2⟩],
   [⟨6, (103/280), (31/84), (1/4), (161018391/625000000), (4825468619/2500000000), (72500000000000000000000/405339363996101334840999), 3⟩],
   (4747505000000/7326161010503)⟩

theorem checked4 : input4.check 16 strip309Cell4 strip309Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨6, (103/280), (31/84), (1/4), (161018391/625000000), (4825468619/2500000000), (72500000000000000000000/405339363996101334840999), 3⟩],
   [⟨6, (103/280), (31/84), (1/2), (505424463/1000000000), (4825468619/2500000000), (125000000000000000000000/405339363996101334840999), 3⟩],
   (24016790000000/21978483031509)⟩

theorem checked5 : input5.check 16 strip309Cell5 strip309Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨7, (103/280), (31/84), (-1/2), (-3916925831/10000000000), (4825468619/2500000000), (125000000000000000000000/405339363996101334840999), 3⟩],
   [⟨7, (103/280), (31/84), 0, (329483801/2000000000), (4825468619/2500000000), (230000000000000000000000/405339363996101334840999), 4⟩],
   (87372658460526441051/73261610105030000000)⟩

theorem checked6 : input6.check 16 strip309Cell6 strip309Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip309Box1.domain 16)
  | 4 => some ⟨strip309Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip309Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip309Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip309Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip309
