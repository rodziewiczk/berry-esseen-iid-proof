module

public import Step15.CountPlacement.Strip269

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip269

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (269/840), (9/28), 0, (137315543/5000000000), (18087796089/10000000000), (-14375000000000000000000/31653643154710664226433), 3⟩],
   [⟨4, (269/840), (9/28), (1/8), (1502594047/10000000000), (18087796089/10000000000), (-12187500000000000000000/31653643154710664226433), 3⟩],
   (-815708069386646770283491190408337693/725116371013116645062500000000000000)⟩

theorem checked0 : input0.check 15 strip269Cell0 strip269Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (269/840), (77/240), (1/8), (1596010029/10000000000), (18078964527/10000000000), (-859375000000000000000/2259870565560217252697), 3⟩],
   [⟨4, (269/840), (77/240), (3/16), (444824159/2000000000), (18078964527/10000000000), (-781250000000000000000/2259870565560217252697), 3⟩],
   (-2757716372374804687500/2641530385779047030471)⟩

theorem checked1 : input1.check 15 strip269Cell1 strip269Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (77/240), (9/28), (1/8), (160238713/1000000000), (18087796089/10000000000), (-12187500000000000000000/31653643154710664226433), 3⟩],
   [⟨4, (77/240), (9/28), (3/16), (557621559/2500000000), (18087796089/10000000000), (-11093750000000000000000/31653643154710664226433), 3⟩],
   (-133092227847656250000/126086699122144117357)⟩

theorem checked2 : input2.check 15 strip269Cell2 strip269Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (269/840), (9/28), (-13/16), (-1589106241/2000000000), (18087796089/10000000000), (-11093750000000000000000/31653643154710664226433), 3⟩],
   [⟨5, (269/840), (9/28), (-3/4), (-1833369537/2500000000), (18087796089/10000000000), (-10000000000000000000000/31653643154710664226433), 2⟩],
   (-208908711969433593750/220435376787987460099)⟩

theorem checked3 : input3.check 15 strip269Cell3 strip269Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (269/840), (9/28), (-3/4), (-1833369537/2500000000), (18087796089/10000000000), (-10000000000000000000000/31653643154710664226433), 2⟩],
   [⟨5, (269/840), (9/28), (-1/2), (-18847357/39062500), (18087796089/10000000000), (-5625000000000000000000/31653643154710664226433), 2⟩],
   (-78774674514325091170533/125963072450278548628000)⟩

theorem checked4 : input4.check 15 strip269Cell4 strip269Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip269Box0.domain 15)
  | 0 => some ⟨strip269Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip269Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip269Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip269Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip269Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip269Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip269
