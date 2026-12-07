module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2807981/2000000), (7994627/5000000), (6664399/2000000)⟩],
    .empty⟩

theorem checked2254 : row2254.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2803913/2000000), (7977513/5000000), (6636729/2000000)⟩],
    .empty⟩

theorem checked2255 : row2255.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6998759/5000000), (3171119/2000000), (2065179/625000)⟩],
    .empty⟩

theorem checked2256 : row2256.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13933557/10000000), (7850179/5000000), (4108631/1250000)⟩],
    .empty⟩

theorem checked2257 : row2257.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13908153/10000000), (7790939/5000000), (32723589/10000000)⟩],
    .empty⟩

theorem checked2258 : row2258.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13856251/10000000), (15441029/10000000), (16278467/5000000)⟩],
    .empty⟩

theorem checked2259 : row2259.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(864223/625000), (15322881/10000000), (32406943/10000000)⟩],
    .empty⟩

theorem checked2260 : row2260.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2754533/2000000), (3036537/2000000), (4029507/1250000)⟩],
    .empty⟩

theorem checked2261 : row2261.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13740789/10000000), (7532459/5000000), (1002553/312500)⟩],
    .empty⟩

theorem checked2262 : row2262.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13669129/10000000), (1864121/1250000), (31896239/10000000)⟩],
    .empty⟩

theorem checked2263 : row2263.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13634147/10000000), (14795661/10000000), (15868841/5000000)⟩],
    .empty⟩

theorem checked2264 : row2264.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13569579/10000000), (7328461/5000000), (15775283/5000000)⟩],
    .empty⟩

theorem checked2265 : row2265.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6719701/5000000), (14540091/10000000), (6238763/2000000)⟩],
    .empty⟩

theorem checked2266 : row2266.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13271497/10000000), (7195457/5000000), (30806183/10000000)⟩],
    .empty⟩

theorem checked2267 : row2267.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed161 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2254, checked2254⟩
  | ⟨1, _⟩ => ⟨row2255, checked2255⟩
  | ⟨2, _⟩ => ⟨row2256, checked2256⟩
  | ⟨3, _⟩ => ⟨row2257, checked2257⟩
  | ⟨4, _⟩ => ⟨row2258, checked2258⟩
  | ⟨5, _⟩ => ⟨row2259, checked2259⟩
  | ⟨6, _⟩ => ⟨row2260, checked2260⟩
  | ⟨7, _⟩ => ⟨row2261, checked2261⟩
  | ⟨8, _⟩ => ⟨row2262, checked2262⟩
  | ⟨9, _⟩ => ⟨row2263, checked2263⟩
  | ⟨10, _⟩ => ⟨row2264, checked2264⟩
  | ⟨11, _⟩ => ⟨row2265, checked2265⟩
  | ⟨12, _⟩ => ⟨row2266, checked2266⟩
  | ⟨13, _⟩ => ⟨row2267, checked2267⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
