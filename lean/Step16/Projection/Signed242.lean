module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(74903/100000), (589921/312500), (15396097/10000000)⟩],
    .empty⟩

theorem checked3388 : row3388.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(471537/625000), (9387593/5000000), (7885267/5000000)⟩],
    .empty⟩

theorem checked3389 : row3389.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1492879/2000000), (18379591/10000000), (16076727/10000000)⟩],
    .empty⟩

theorem checked3390 : row3390.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3690783/5000000), (17978663/10000000), (4087057/2500000)⟩],
    .empty⟩

theorem checked3391 : row3391.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(293051/400000), (4402107/2500000), (16608387/10000000)⟩],
    .empty⟩

theorem checked3392 : row3392.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7326169/10000000), (4366173/2500000), (17069069/10000000)⟩],
    .empty⟩

theorem checked3393 : row3393.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7313727/10000000), (8642109/5000000), (17482953/10000000)⟩],
    .empty⟩

theorem checked3394 : row3394.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(234541/312500), (17111867/10000000), (715751/400000)⟩],
    .empty⟩

theorem checked3395 : row3395.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7657031/10000000), (1055803/625000), (18245871/10000000)⟩,
     ⟨(4842231/10000000), (9205713/10000000), (1087579/1000000)⟩],
    .empty⟩

theorem checked3396 : row3396.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7799333/10000000), (16655377/10000000), (3713169/2000000)⟩,
     ⟨(4921029/10000000), (1125999/1250000), (2750963/2500000)⟩],
    .empty⟩

theorem checked3397 : row3397.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7963079/10000000), (16428343/10000000), (3775901/2000000)⟩,
     ⟨(99221/200000), (2201791/2500000), (5502593/5000000)⟩],
    .empty⟩

theorem checked3398 : row3398.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8083/10000), (4039031/2500000), (9566461/5000000)⟩,
     ⟨(4991109/10000000), (4298689/5000000), (10975779/10000000)⟩],
    .empty⟩

theorem checked3399 : row3399.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8190257/10000000), (1983451/1250000), (19352381/10000000)⟩,
     ⟨(5012867/10000000), (1047823/1250000), (2184407/2000000)⟩],
    .empty⟩

theorem checked3400 : row3400.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2054113/2500000), (15534981/10000000), (485641/250000)⟩,
     ⟨(2486617/5000000), (1631069/2000000), (5333679/5000000)⟩],
    .empty⟩

theorem checked3401 : row3401.check Seed.band07.val.rho (Seed.band07.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed242 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3388, checked3388⟩
  | ⟨1, _⟩ => ⟨row3389, checked3389⟩
  | ⟨2, _⟩ => ⟨row3390, checked3390⟩
  | ⟨3, _⟩ => ⟨row3391, checked3391⟩
  | ⟨4, _⟩ => ⟨row3392, checked3392⟩
  | ⟨5, _⟩ => ⟨row3393, checked3393⟩
  | ⟨6, _⟩ => ⟨row3394, checked3394⟩
  | ⟨7, _⟩ => ⟨row3395, checked3395⟩
  | ⟨8, _⟩ => ⟨row3396, checked3396⟩
  | ⟨9, _⟩ => ⟨row3397, checked3397⟩
  | ⟨10, _⟩ => ⟨row3398, checked3398⟩
  | ⟨11, _⟩ => ⟨row3399, checked3399⟩
  | ⟨12, _⟩ => ⟨row3400, checked3400⟩
  | ⟨13, _⟩ => ⟨row3401, checked3401⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
