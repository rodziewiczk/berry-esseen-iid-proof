module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7822287/10000000), (394059/200000), (4357993/2500000)⟩],
    .empty⟩

theorem checked4270 : row4270.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1967201/2500000), (19534221/10000000), (2235797/1250000)⟩],
    .empty⟩

theorem checked4271 : row4271.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3889027/5000000), (19062369/10000000), (2281801/1250000)⟩],
    .empty⟩

theorem checked4272 : row4272.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7712613/10000000), (18608027/10000000), (4648673/2500000)⟩],
    .empty⟩

theorem checked4273 : row4273.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7818693/10000000), (9057723/5000000), (9425267/5000000)⟩],
    .empty⟩

theorem checked4274 : row4274.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7979223/10000000), (8814433/5000000), (9529031/5000000)⟩],
    .empty⟩

theorem checked4275 : row4275.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12786/15625), (17308127/10000000), (4853183/2500000)⟩],
    .empty⟩

theorem checked4276 : row4276.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4211451/5000000), (4275209/2500000), (1988357/1000000)⟩],
    .empty⟩

theorem checked4277 : row4277.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8616251/10000000), (3368001/2000000), (10141457/5000000)⟩],
    .empty⟩

theorem checked4278 : row4278.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8792083/10000000), (8276697/5000000), (1031751/500000)⟩],
    .empty⟩

theorem checked4279 : row4279.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(69911/78125), (129937/80000), (20939001/10000000)⟩,
     ⟨(1043829/2000000), (2179077/2500000), (5875693/5000000)⟩],
    .empty⟩

theorem checked4280 : row4280.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9084323/10000000), (15907451/10000000), (21194161/10000000)⟩,
     ⟨(327031/625000), (4228279/5000000), (5830079/5000000)⟩],
    .empty⟩

theorem checked4281 : row4281.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9198007/10000000), (3110151/2000000), (21399983/10000000)⟩,
     ⟨(5231579/10000000), (1023761/1250000), (230601/200000)⟩],
    .empty⟩

theorem checked4282 : row4282.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4283 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9206101/10000000), (15149877/10000000), (4284461/2000000)⟩],
    .empty⟩

theorem checked4283 : row4283.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed305 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4270, checked4270⟩
  | ⟨1, _⟩ => ⟨row4271, checked4271⟩
  | ⟨2, _⟩ => ⟨row4272, checked4272⟩
  | ⟨3, _⟩ => ⟨row4273, checked4273⟩
  | ⟨4, _⟩ => ⟨row4274, checked4274⟩
  | ⟨5, _⟩ => ⟨row4275, checked4275⟩
  | ⟨6, _⟩ => ⟨row4276, checked4276⟩
  | ⟨7, _⟩ => ⟨row4277, checked4277⟩
  | ⟨8, _⟩ => ⟨row4278, checked4278⟩
  | ⟨9, _⟩ => ⟨row4279, checked4279⟩
  | ⟨10, _⟩ => ⟨row4280, checked4280⟩
  | ⟨11, _⟩ => ⟨row4281, checked4281⟩
  | ⟨12, _⟩ => ⟨row4282, checked4282⟩
  | ⟨13, _⟩ => ⟨row4283, checked4283⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
