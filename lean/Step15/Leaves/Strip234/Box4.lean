module

public import Step15.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip234

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), (-1/4), (-138468501/625000000), (17385130777/10000000000), (-3906250000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   (-5383106205034858339673606704544463/15612626405112103290625000000000000)⟩

theorem checked19 : input19.check 15 strip234Cell19 strip234Box4.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), (1/8), (1537711489/10000000000), (17385130777/10000000000), (-625000000000000000000/15211989427397459013667), 2⟩],
   (-6830985207812500000/64948525845266349689)⟩

theorem checked20 : input20.check 15 strip234Cell20 strip234Box4.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (67/240), (1/8), (1637221717/10000000000), (8686900459/5000000000), (-625000000000000000000/17373800915225814516149), 2⟩],
   [⟨4, (39/140), (67/240), (3/16), (1135396821/5000000000), (8686900459/5000000000), 0, 2⟩],
   (1728125000/87417738291)⟩

theorem checked21 : input21.check 15 strip234Cell21 strip234Box4.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (67/240), (47/168), (1/8), (40734153/250000000), (17385130777/10000000000), (-625000000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (67/240), (47/168), (3/16), (141425101/625000000), (17385130777/10000000000), (-78125000000000000000/15211989427397459013667), 2⟩],
   0⟩

theorem checked22 : input22.check 15 strip234Cell22 strip234Box4.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (39/140), (47/168), (-13/16), (-7444624773/10000000000), (17385130777/10000000000), (-78125000000000000000/15211989427397459013667), 2⟩],
   [⟨5, (39/140), (47/168), (-3/4), (-1339847707/2000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   (13825000000/87417738291)⟩

theorem checked23 : input23.check 15 strip234Cell23 strip234Box4.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (39/140), (47/168), (-3/4), (-1339847707/2000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   [⟨5, (39/140), (47/168), (-1/2), (-3735503071/10000000000), (17385130777/10000000000), (132812500000000000000/760599471539512358019), 2⟩],
   (4447389989247303/11207402345000000)⟩

theorem checked24 : input24.check 15 strip234Cell24 strip234Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip234Box4.domain 15)
  | 19 => some ⟨strip234Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip234Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip234Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip234Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip234Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip234Cell24, input24.certify checked24⟩
  | _ => none

theorem covers4 : strip234Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip234
