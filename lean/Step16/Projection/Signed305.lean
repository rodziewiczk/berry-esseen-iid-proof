module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4247799/5000000), (9926407/5000000), (17589253/10000000)⟩],
    .empty⟩

theorem checked4270 : row4270.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8550387/10000000), (4921563/2500000), (4510993/2500000)⟩],
    .empty⟩

theorem checked4271 : row4271.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(528511/625000), (19215459/10000000), (18410273/10000000)⟩],
    .empty⟩

theorem checked4272 : row4272.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1678361/2000000), (938217/500000), (18751051/10000000)⟩],
    .empty⟩

theorem checked4273 : row4273.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(850291/1000000), (365459/200000), (4751353/2500000)⟩],
    .empty⟩

theorem checked4274 : row4274.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8676691/10000000), (1111757/625000), (9606063/5000000)⟩],
    .empty⟩

theorem checked4275 : row4275.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2223471/2500000), (2183439/1250000), (19564527/10000000)⟩],
    .empty⟩

theorem checked4276 : row4276.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9151701/10000000), (539457/312500), (5008827/2500000)⟩],
    .empty⟩

theorem checked4277 : row4277.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(935763/1000000), (2125329/1250000), (2043319/1000000)⟩],
    .empty⟩

theorem checked4278 : row4278.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9544893/10000000), (16716883/10000000), (831359/400000)⟩,
     ⟨(703399/1250000), (1136453/1250000), (12020173/10000000)⟩],
    .empty⟩

theorem checked4279 : row4279.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9711587/10000000), (8203243/5000000), (21086777/10000000)⟩,
     ⟨(707637/1250000), (8839443/10000000), (1497159/1250000)⟩],
    .empty⟩

theorem checked4280 : row4280.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9856109/10000000), (401817/250000), (213409/100000)⟩,
     ⟨(2840031/5000000), (1715773/2000000), (11897491/10000000)⟩],
    .empty⟩

theorem checked4281 : row4281.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4988581/5000000), (7858417/5000000), (673307/312500)⟩,
     ⟨(5683651/10000000), (8311173/10000000), (11779163/10000000)⟩],
    .empty⟩

theorem checked4282 : row4282.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9983461/10000000), (15311103/10000000), (10783147/5000000)⟩,
     ⟨(1406719/2500000), (8027439/10000000), (2298687/2000000)⟩],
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

end Sharp.Step16.Projection
