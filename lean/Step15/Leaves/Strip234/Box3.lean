module

public import Step15.CountPlacement.Strip234

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip234

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), (-1/4), (-138468501/625000000), (17385130777/10000000000), (-3906250000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   (-629899080250639333933063764476122131/1812599772516306444896875000000000000)⟩

theorem checked12 : input12.check 15 strip234Cell12 strip234Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (47/168), 0, (68785859/2500000000), (17385130777/10000000000), (-1718750000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (39/140), (47/168), (1/8), (1537711489/10000000000), (17385130777/10000000000), (-625000000000000000000/15211989427397459013667), 2⟩],
   (-61478866870312500000/580031927205218062367)⟩

theorem checked13 : input13.check 15 strip234Cell13 strip234Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (39/140), (67/240), (1/8), (1637221717/10000000000), (8686900459/5000000000), (-625000000000000000000/17373800915225814516149), 2⟩],
   [⟨4, (39/140), (67/240), (3/16), (1135396821/5000000000), (8686900459/5000000000), 0, 2⟩],
   (1728125000/87417738291)⟩

theorem checked14 : input14.check 15 strip234Cell14 strip234Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (67/240), (47/168), (1/8), (40734153/250000000), (17385130777/10000000000), (-625000000000000000000/15211989427397459013667), 2⟩],
   [⟨4, (67/240), (47/168), (3/16), (141425101/625000000), (17385130777/10000000000), (-78125000000000000000/15211989427397459013667), 2⟩],
   0⟩

theorem checked15 : input15.check 15 strip234Cell15 strip234Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (39/140), (67/240), (-13/16), (-7326921237/10000000000), (8686900459/5000000000), 0, 2⟩],
   [⟨5, (39/140), (67/240), (-3/4), (-822638517/1250000000), (8686900459/5000000000), (4882812500000000000/135732819680494404363), 2⟩],
   (13825000000/87417738291)⟩

theorem checked16 : input16.check 15 strip234Cell16 strip234Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (67/240), (47/168), (-13/16), (-7344201631/10000000000), (17385130777/10000000000), (-78125000000000000000/15211989427397459013667), 2⟩],
   [⟨5, (67/240), (47/168), (-3/4), (-3300307829/5000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   (7181100000000/51996021776237)⟩

theorem checked17 : input17.check 15 strip234Cell17 strip234Box3.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨5, (39/140), (47/168), (-3/4), (-1339847707/2000000000), (17385130777/10000000000), (7812500000000000000/253533157179837452673), 2⟩],
   [⟨5, (39/140), (47/168), (-1/2), (-3735503071/10000000000), (17385130777/10000000000), (132812500000000000000/760599471539512358019), 2⟩],
   (173001493284594877/437088691455000000)⟩

theorem checked18 : input18.check 15 strip234Cell18 strip234Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip234Box3.domain 15)
  | 12 => some ⟨strip234Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip234Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip234Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip234Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip234Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip234Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip234Cell18, input18.certify checked18⟩
  | _ => none

theorem covers3 : strip234Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip234
