module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12130173/10000000), (9657119/5000000), (5358669/2000000)⟩],
    .empty⟩

theorem checked3262 : row3262.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12207953/10000000), (9443839/5000000), (26717009/10000000)⟩],
    .empty⟩

theorem checked3263 : row3263.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6115429/5000000), (18403447/10000000), (6644901/2500000)⟩],
    .empty⟩

theorem checked3264 : row3264.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12272479/10000000), (2243537/1250000), (26436081/10000000)⟩],
    .empty⟩

theorem checked3265 : row3265.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6129577/5000000), (8730619/5000000), (1639701/625000)⟩],
    .empty⟩

theorem checked3266 : row3266.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12224663/10000000), (8485569/5000000), (26002731/10000000)⟩],
    .empty⟩

theorem checked3267 : row3267.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2442283/2000000), (16513699/10000000), (3221183/1250000)⟩],
    .empty⟩

theorem checked3268 : row3268.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12144201/10000000), (16026743/10000000), (1019359/400000)⟩],
    .empty⟩

theorem checked3269 : row3269.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1202139/1000000), (7754643/5000000), (5029311/2000000)⟩],
    .empty⟩

theorem checked3270 : row3270.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11920237/10000000), (15042479/10000000), (992461/400000)⟩,
     ⟨(768141/1000000), (4817557/5000000), (3729933/2500000)⟩],
    .empty⟩

theorem checked3271 : row3271.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5896127/5000000), (2913841/2000000), (24446161/10000000)⟩,
     ⟨(7604263/10000000), (1166551/1250000), (7333737/5000000)⟩],
    .empty⟩

theorem checked3272 : row3272.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1457659/1250000), (7054221/5000000), (24067569/10000000)⟩,
     ⟨(7520237/10000000), (4517359/5000000), (7199901/5000000)⟩],
    .empty⟩

theorem checked3273 : row3273.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11461209/10000000), (13607379/10000000), (11815521/5000000)⟩,
     ⟨(7421039/10000000), (8731967/10000000), (14103523/10000000)⟩],
    .empty⟩

theorem checked3274 : row3274.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3275 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11023337/10000000), (13111421/10000000), (5684641/2500000)⟩],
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

end Sharp.Step15.Projection
