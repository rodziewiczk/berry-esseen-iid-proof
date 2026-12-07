module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row84 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8051/25000), (6157937/5000000), (14242907/10000000)⟩],
    .empty⟩

theorem checked84 : row84.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row85 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3222637/10000000), (76911/62500), (14250237/10000000)⟩],
    .empty⟩

theorem checked85 : row85.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row86 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3224743/10000000), (6131243/5000000), (14256771/10000000)⟩],
    .empty⟩

theorem checked86 : row86.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row87 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3210953/10000000), (2433117/2000000), (7118391/5000000)⟩],
    .empty⟩

theorem checked87 : row87.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row88 : ProjectionRecord :=
  ⟨.defect,
    [⟨(642559/2000000), (3023993/2500000), (14241771/10000000)⟩],
    .empty⟩

theorem checked88 : row88.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row89 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1607251/5000000), (12026391/10000000), (14245971/10000000)⟩],
    .empty⟩

theorem checked89 : row89.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row90 : ProjectionRecord :=
  ⟨.defect,
    [⟨(402009/1250000), (2391369/2000000), (1781173/1250000)⟩],
    .empty⟩

theorem checked90 : row90.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row91 : ProjectionRecord :=
  ⟨.defect,
    [⟨(643501/2000000), (2377467/2000000), (2850403/2000000)⟩],
    .empty⟩

theorem checked91 : row91.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row92 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3218797/10000000), (2363573/2000000), (2850773/2000000)⟩],
    .empty⟩

theorem checked92 : row92.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row93 : ProjectionRecord :=
  ⟨.defect,
    [⟨(804987/2500000), (11748437/10000000), (14254937/10000000)⟩],
    .empty⟩

theorem checked93 : row93.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row94 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3220957/10000000), (11679053/10000000), (7127617/5000000)⟩],
    .empty⟩

theorem checked94 : row94.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row95 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1610911/5000000), (11609717/10000000), (356369/250000)⟩],
    .empty⟩

theorem checked95 : row95.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row96 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1608371/5000000), (1154043/1000000), (1422287/1000000)⟩],
    .empty⟩

theorem checked96 : row96.check Seed.band00.val.rho (Seed.band00.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row97 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3204641/10000000), (2868331/2500000), (7076939/5000000)⟩],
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

end Sharp.Eighteen.Projection
