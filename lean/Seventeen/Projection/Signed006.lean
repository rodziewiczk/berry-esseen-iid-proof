module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row84 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1732131/5000000), (6201869/5000000), (573087/400000)⟩],
    .empty⟩

theorem checked84 : row84.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row85 : ProjectionRecord :=
  ⟨.defect,
    [⟨(866657/2500000), (12393509/10000000), (2866869/2000000)⟩],
    .empty⟩

theorem checked85 : row85.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row86 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3468857/10000000), (494007/400000), (179259/125000)⟩],
    .empty⟩

theorem checked86 : row86.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row87 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1726617/5000000), (3062961/2500000), (14319217/10000000)⟩],
    .empty⟩

theorem checked87 : row87.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row88 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1727591/5000000), (6091107/5000000), (14324053/10000000)⟩],
    .empty⟩

theorem checked88 : row88.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row89 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3456987/10000000), (1514077/1250000), (14328101/10000000)⟩],
    .empty⟩

theorem checked89 : row89.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row90 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3458647/10000000), (3010763/2500000), (2866273/2000000)⟩],
    .empty⟩

theorem checked90 : row90.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row91 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10813/31250), (2993381/2500000), (14333847/10000000)⟩],
    .empty⟩

theorem checked91 : row91.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row92 : ProjectionRecord :=
  ⟨.defect,
    [⟨(138461/400000), (2976009/2500000), (286711/200000)⟩,
     ⟨(2500411/10000000), (3471187/5000000), (872323/1000000)⟩],
    .empty⟩

theorem checked92 : row92.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row93 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3462741/10000000), (11834589/10000000), (7168239/5000000)⟩,
     ⟨(312259/1250000), (1725721/2500000), (8719377/10000000)⟩],
    .empty⟩

theorem checked93 : row93.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row94 : ProjectionRecord :=
  ⟨.defect,
    [⟨(692761/2000000), (5882593/5000000), (1792079/1250000)⟩,
     ⟨(2495667/10000000), (6863369/10000000), (68087/78125)⟩],
    .empty⟩

theorem checked94 : row94.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row95 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3464717/10000000), (1169583/1000000), (2867203/2000000)⟩,
     ⟨(1246597/5000000), (6823833/10000000), (4355253/5000000)⟩],
    .empty⟩

theorem checked95 : row95.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row96 : ProjectionRecord :=
  ⟨.defect,
    [⟨(86483/250000), (11626523/10000000), (894003/625000)⟩,
     ⟨(1243889/5000000), (6783481/10000000), (8686533/10000000)⟩],
    .empty⟩

theorem checked96 : row96.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row97 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3446473/10000000), (2889317/2500000), (14235057/10000000)⟩,
     ⟨(2478859/10000000), (6742107/10000000), (4319807/5000000)⟩],
    .empty⟩

theorem checked97 : row97.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed006 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row84, checked84⟩
  | ⟨1, _⟩ => ⟨row85, checked85⟩
  | ⟨2, _⟩ => ⟨row86, checked86⟩
  | ⟨3, _⟩ => ⟨row87, checked87⟩
  | ⟨4, _⟩ => ⟨row88, checked88⟩
  | ⟨5, _⟩ => ⟨row89, checked89⟩
  | ⟨6, _⟩ => ⟨row90, checked90⟩
  | ⟨7, _⟩ => ⟨row91, checked91⟩
  | ⟨8, _⟩ => ⟨row92, checked92⟩
  | ⟨9, _⟩ => ⟨row93, checked93⟩
  | ⟨10, _⟩ => ⟨row94, checked94⟩
  | ⟨11, _⟩ => ⟨row95, checked95⟩
  | ⟨12, _⟩ => ⟨row96, checked96⟩
  | ⟨13, _⟩ => ⟨row97, checked97⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
