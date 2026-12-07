module

public import Step15.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip234

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [(3/2)],
   [⟨4, (39/140), (47/168), (-3/4), (-6882918079/10000000000), (17385130777/10000000000), (-8281250000000000000000/15211989427397459013667), 3⟩],
   [⟨4, (39/140), (47/168), (-1/2), (-2308144803/5000000000), (17385130777/10000000000), (-6093750000000000000000/15211989427397459013667), 3⟩],
   (-16328906170085172481395676440235204227/13586667579965335297000000000000000000)⟩

theorem checked0 : input0.check 15 strip234Cell0 strip234Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (39/140), (47/168), (-1/2), (-2308144803/5000000000), (17385130777/10000000000), (-6093750000000000000000/15211989427397459013667), 3⟩],
   [⟨4, (39/140), (47/168), (-3/8), (-85751761/250000000), (17385130777/10000000000), (-5000000000000000000000/15211989427397459013667), 2⟩],
   (-45226051270312500000/44940515841423801367)⟩

theorem checked1 : input1.check 15 strip234Cell1 strip234Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [(3/2)],
   [⟨4, (39/140), (47/168), (-3/8), (-85751761/250000000), (17385130777/10000000000), (-5000000000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), (-5/16), (-2825978397/10000000000), (17385130777/10000000000), (-4453125000000000000000/15211989427397459013667), 2⟩],
   (-536467708218750000000/584226705938509417771)⟩

theorem checked2 : input2.check 15 strip234Cell2 strip234Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), (-5/16), (-2825978397/10000000000), (17385130777/10000000000), (-4453125000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), (-1/4), (-138468501/625000000), (17385130777/10000000000), (-3906250000000000000000/15211989427397459013667), 2⟩],
   (-473733707540625000000/584226705938509417771)⟩

theorem checked3 : input3.check 15 strip234Cell3 strip234Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), (-1/4), (-138468501/625000000), (17385130777/10000000000), (-3906250000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   (-3190436640620759883602487/4673813647508075342168000)⟩

theorem checked4 : input4.check 15 strip234Cell4 strip234Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip234Box0.domain 15)
  | 0 => some ⟨strip234Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip234Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip234Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip234Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip234Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip234Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip234
