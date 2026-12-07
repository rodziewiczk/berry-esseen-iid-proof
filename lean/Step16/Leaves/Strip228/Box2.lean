module

public import Step16.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip228

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), (-1/4), (-135912837/625000000), (8906130529/5000000000), (-2007812500/5844648159), 3⟩],
   [⟨4, (19/70), (229/840), 0, (269021641/10000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   (-87610016194628199374310965750273427/127028183244971375312500000000000000)⟩

theorem checked9 : input9.check 16 strip228Cell9 strip228Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (229/840), 0, (269021641/10000000000), (8906130529/5000000000), (-62500000/307613061), 2⟩],
   [⟨4, (19/70), (229/840), (1/8), (1517899319/10000000000), (8906130529/5000000000), (-777343750/5844648159), 2⟩],
   (-159523223562500000/363701745711918043)⟩

theorem checked10 : input10.check 16 strip228Cell10 strip228Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (19/70), (457/1680), (1/8), (324397621/2000000000), (8900041721/5000000000), (-596875000/4672521903), 2⟩],
   [⟨4, (19/70), (457/1680), (3/16), (2252002391/10000000000), (8900041721/5000000000), (-432812500/4672521903), 2⟩],
   (-35024914431076171875/110352506134400861689)⟩

theorem checked11 : input11.check 16 strip228Cell11 strip228Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (457/1680), (229/840), (1/8), (323523613/2000000000), (8906130529/5000000000), (-777343750/5844648159), 2⟩],
   [⟨4, (457/1680), (229/840), (3/16), (2247485637/10000000000), (8906130529/5000000000), (-572265625/5844648159), 2⟩],
   (-4017313844111039062500/11957465082211401490069)⟩

theorem checked12 : input12.check 16 strip228Cell12 strip228Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (19/70), (457/1680), (-13/16), (-1496262623/2000000000), (8900041721/5000000000), (-432812500/4672521903), 2⟩],
   [⟨5, (19/70), (457/1680), (-25/32), (-1782021953/2500000000), (8900041721/5000000000), (-350781250/4672521903), 2⟩],
   (-224711711252505859375/882820049075206893512)⟩

theorem checked13 : input13.check 16 strip228Cell13 strip228Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (19/70), (457/1680), (-25/32), (-1782021953/2500000000), (8900041721/5000000000), (-350781250/4672521903), 2⟩],
   [⟨5, (19/70), (457/1680), (-3/4), (-338719833/500000000), (8900041721/5000000000), (-268750000/4672521903), 2⟩],
   (-84189269460994140625/441410024537603446756)⟩

theorem checked14 : input14.check 16 strip228Cell14 strip228Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (457/1680), (61/224), (-13/16), (-3717700833/5000000000), (17806177271/10000000000), (-2968750000/31160810219), 2⟩],
   [⟨5, (457/1680), (61/224), (-25/32), (-3541534431/5000000000), (17806177271/10000000000), (-2421875000/31160810219), 2⟩],
   (-23253939393005562500000/84949066227358062434769)⟩

theorem checked15 : input15.check 16 strip228Cell15 strip228Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (61/224), (229/840), (-13/16), (-1860423549/2500000000), (8906130529/5000000000), (-572265625/5844648159), 2⟩],
   [⟨5, (61/224), (229/840), (-25/32), (-7089904689/10000000000), (8906130529/5000000000), (-939453125/11689296318), 2⟩],
   (-987413943288281250/3487257914767214177)⟩

theorem checked16 : input16.check 16 strip228Cell16 strip228Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (457/1680), (229/840), (-25/32), (-3570891737/5000000000), (8906130529/5000000000), (-939453125/11689296318), 2⟩],
   [⟨5, (457/1680), (229/840), (-3/4), (-848644491/1250000000), (8906130529/5000000000), (-367187500/5844648159), 2⟩],
   (-2508656663218412109375/11957465082211401490069)⟩

theorem checked17 : input17.check 16 strip228Cell17 strip228Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨5, (19/70), (229/840), (-3/4), (-1378497187/2000000000), (8906130529/5000000000), (-367187500/5844648159), 2⟩],
   [⟨5, (19/70), (229/840), (-1/2), (-1015258771/2500000000), (8906130529/5000000000), (5800000000000000000000/74811496452018702874113), 2⟩],
   (225084555591462413/633692712570000000)⟩

theorem checked18 : input18.check 16 strip228Cell18 strip228Box2.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (271462989083449/1000000000000000), (229/840), (-1/2), (-1013843661/2500000000), (8906130529/5000000000), (5800000000000000000000/74811496452018702874113), 2⟩],
   [⟨5, (271462989083449/1000000000000000), (229/840), 0, (727989991/5000000000), (8906130529/5000000000), (26800000000000000000000/74811496452018702874113), 3⟩],
   (78090560103160429000000000000000000000/219878810157106037188666827639281815377)⟩

theorem checked19 : input19.check 16 strip228Cell19 strip228Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip228Box2.domain 16)
  | 9 => some ⟨strip228Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip228Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip228Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip228Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip228Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip228Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip228Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip228Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip228Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip228Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip228Cell19, input19.certify checked19⟩
  | _ => none

theorem covers2 : strip228Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip228
