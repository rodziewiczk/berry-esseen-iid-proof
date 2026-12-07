module

public import Step16.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip223

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (223/840), (4/15), (-1/4), (-2150865281/10000000000), (17688665549/10000000000), (-3875000000/13266499161), 2⟩],
   [⟨4, (223/840), (4/15), 0, (318093849/10000000000), (17688665549/10000000000), (-2000000000/13266499161), 2⟩],
   (-511212495903193931157237034651503987/1009963740364078420498046875000000000)⟩

theorem checked6 : input6.check 16 strip223Cell6 strip223Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (223/840), (4/15), 0, (318093849/10000000000), (17688665549/10000000000), (-2000000000/13266499161), 2⟩],
   [⟨4, (223/840), (4/15), (1/8), (786915467/5000000000), (17688665549/10000000000), (-1062500000/13266499161), 2⟩],
   (-26199827854031250000/103420287013281630259)⟩

theorem checked7 : input7.check 16 strip223Cell7 strip223Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (223/840), (149/560), (1/8), (839607009/5000000000), (4419020519/2500000000), (-1156250000/15466571813), 2⟩],
   [⟨4, (223/840), (149/560), (3/16), (1155398073/5000000000), (4419020519/2500000000), (-609375000/15466571813), 2⟩],
   (-80622964719582031250/642219000933871572019)⟩

theorem checked8 : input8.check 16 strip223Cell8 strip223Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (149/560), (4/15), (1/8), (1672364841/10000000000), (17688665549/10000000000), (-1062500000/13266499161), 2⟩],
   [⟨4, (149/560), (4/15), (3/16), (1151891083/5000000000), (17688665549/10000000000), (-593750000/13266499161), 2⟩],
   (-96780233748046875/667105791740712919)⟩

theorem checked9 : input9.check 16 strip223Cell9 strip223Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (223/840), (149/560), (-13/16), (-57312669/78125000), (4419020519/2500000000), (-609375000/15466571813), 2⟩],
   [⟨5, (223/840), (149/560), (-3/4), (-3303446759/5000000000), (4419020519/2500000000), (-62500000/15466571813), 2⟩],
   (1675590000000/303791598367063)⟩

theorem checked10 : input10.check 16 strip223Cell10 strip223Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (149/560), (4/15), (-13/16), (-114878073/156250000), (17688665549/10000000000), (-593750000/13266499161), 2⟩],
   [⟨5, (149/560), (4/15), (-3/4), (-1656335531/2500000000), (17688665549/10000000000), (-125000000/13266499161), 2⟩],
   (-228807972279296875/15343433210036397137)⟩

theorem checked11 : input11.check 16 strip223Cell11 strip223Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (223/840), (4/15), (-3/4), (-841218451/1250000000), (17688665549/10000000000), (-125000000/13266499161), 2⟩],
   [⟨5, (223/840), (4/15), (-1/2), (-764468767/2000000000), (17688665549/10000000000), (1750000000000000000000/13266499164003316624791), 2⟩],
   (8477367357626660997/23733718622426796875)⟩

theorem checked12 : input12.check 16 strip223Cell12 strip223Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip223Box2.domain 16)
  | 6 => some ⟨strip223Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip223Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip223Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip223Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip223Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip223Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip223Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip223Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip223
