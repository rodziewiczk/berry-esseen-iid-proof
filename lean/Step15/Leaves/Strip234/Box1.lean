module

public import Step15.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip234

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (39/140), (47/168), (-3/4), (-6882918079/10000000000), (17385130777/10000000000), (-8281250000000000000000/15211989427397459013667), 3⟩],
   [⟨4, (39/140), (47/168), (-1/2), (-2308144803/5000000000), (17385130777/10000000000), (-6093750000000000000000/15211989427397459013667), 3⟩],
   (-33472347171861696865530455689839849069/27624409729383273469000000000000000000)⟩

theorem checked5 : input5.check 15 strip234Cell5 strip234Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (39/140), (47/168), (-1/2), (-2308144803/5000000000), (17385130777/10000000000), (-6093750000000000000000/15211989427397459013667), 3⟩],
   [⟨4, (39/140), (47/168), (-3/8), (-85751761/250000000), (17385130777/10000000000), (-5000000000000000000000/15211989427397459013667), 2⟩],
   (-2153621489062500000/2124954594567944113)⟩

theorem checked6 : input6.check 15 strip234Cell6 strip234Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), (-3/8), (-85751761/250000000), (17385130777/10000000000), (-5000000000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), (-1/4), (-138468501/625000000), (17385130777/10000000000), (-3906250000000000000000/15211989427397459013667), 2⟩],
   (-22294761900000000000/27624409729383273469)⟩

theorem checked7 : input7.check 15 strip234Cell7 strip234Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), (-1/4), (-138468501/625000000), (17385130777/10000000000), (-3906250000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   (-151925554315274280171547/220995277835066187752000)⟩

theorem checked8 : input8.check 15 strip234Cell8 strip234Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip234Box1.domain 15)
  | 5 => some ⟨strip234Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip234Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip234Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip234Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip234Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip234
