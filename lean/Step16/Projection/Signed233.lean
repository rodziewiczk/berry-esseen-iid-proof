module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11162341/10000000), (9564799/5000000), (26630289/10000000)⟩],
    .empty⟩

theorem checked3262 : row3262.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(702179/625000), (4676021/2500000), (26555951/10000000)⟩],
    .empty⟩

theorem checked3263 : row3263.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2814621/2500000), (2277841/1250000), (13211059/5000000)⟩],
    .empty⟩

theorem checked3264 : row3264.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(225943/200000), (444213/250000), (5256061/2000000)⟩],
    .empty⟩

theorem checked3265 : row3265.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2257367/2000000), (17284271/10000000), (13041347/5000000)⟩],
    .empty⟩

theorem checked3266 : row3266.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(562867/500000), (16797499/10000000), (1615861/625000)⟩],
    .empty⟩

theorem checked3267 : row3267.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(281117/250000), (16340981/10000000), (12810917/5000000)⟩],
    .empty⟩

theorem checked3268 : row3268.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11183923/10000000), (15856781/10000000), (6334793/2500000)⟩],
    .empty⟩

theorem checked3269 : row3269.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2214817/2000000), (1918769/1250000), (12503229/5000000)⟩],
    .empty⟩

theorem checked3270 : row3270.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10981547/10000000), (14886147/10000000), (12336989/5000000)⟩],
    .empty⟩

theorem checked3271 : row3271.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10870821/10000000), (450669/312500), (24316109/10000000)⟩],
    .empty⟩

theorem checked3272 : row3272.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5374553/5000000), (13962219/10000000), (11969451/5000000)⟩],
    .empty⟩

theorem checked3273 : row3273.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10568029/10000000), (2693379/2000000), (587683/250000)⟩],
    .empty⟩

theorem checked3274 : row3274.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10163277/10000000), (3243913/2500000), (22617653/10000000)⟩],
    .empty⟩

theorem checked3275 : row3275.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed233 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3262, checked3262⟩
  | ⟨1, _⟩ => ⟨row3263, checked3263⟩
  | ⟨2, _⟩ => ⟨row3264, checked3264⟩
  | ⟨3, _⟩ => ⟨row3265, checked3265⟩
  | ⟨4, _⟩ => ⟨row3266, checked3266⟩
  | ⟨5, _⟩ => ⟨row3267, checked3267⟩
  | ⟨6, _⟩ => ⟨row3268, checked3268⟩
  | ⟨7, _⟩ => ⟨row3269, checked3269⟩
  | ⟨8, _⟩ => ⟨row3270, checked3270⟩
  | ⟨9, _⟩ => ⟨row3271, checked3271⟩
  | ⟨10, _⟩ => ⟨row3272, checked3272⟩
  | ⟨11, _⟩ => ⟨row3273, checked3273⟩
  | ⟨12, _⟩ => ⟨row3274, checked3274⟩
  | ⟨13, _⟩ => ⟨row3275, checked3275⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
