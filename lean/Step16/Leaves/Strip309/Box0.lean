module

public import Step16.CountPlacement.Strip309

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip309

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨5, (103/280), (31/84), 0, (155806721/10000000000), (4825468619/2500000000), (-23750000000/50667420489), 3⟩],
   [⟨5, (103/280), (31/84), (1/4), (66679549/250000000), (4825468619/2500000000), (-17187500000/50667420489), 2⟩],
   (-1795209039116674799524674341887230840711/1807927560900216097787500000000000000000)⟩

theorem checked0 : input0.check 16 strip309Cell0 strip309Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨5, (103/280), (31/84), (1/4), (66679549/250000000), (4825468619/2500000000), (-17187500000/50667420489), 2⟩],
   [⟨5, (103/280), (31/84), (1/2), (5291196783/10000000000), (4825468619/2500000000), (-10625000000/50667420489), 2⟩],
   (-88828483064400000000/144634204872017287823)⟩

theorem checked1 : input1.check 16 strip309Cell1 strip309Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (103/280), (31/84), (-1/2), (-1008075731/2000000000), (4825468619/2500000000), (-10625000000/50667420489), 2⟩],
   [⟨6, (103/280), (31/84), 0, (10087627/2500000000), (4825468619/2500000000), (20000000000000000000000/405339363996101334840999), 2⟩],
   (4468240000000/21978483031509)⟩

theorem checked2 : input2.check 16 strip309Cell2 strip309Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨6, (103/280), (31/84), 0, (10087627/2500000000), (4825468619/2500000000), (20000000000000000000000/405339363996101334840999), 2⟩],
   [⟨6, (103/280), (31/84), (1/2), (505424463/1000000000), (4825468619/2500000000), (125000000000000000000000/405339363996101334840999), 3⟩],
   (36021379477544058059/109892415157545000000)⟩

theorem checked3 : input3.check 16 strip309Cell3 strip309Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip309Box0.domain 16)
  | 0 => some ⟨strip309Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip309Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip309Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip309Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip309Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip309
