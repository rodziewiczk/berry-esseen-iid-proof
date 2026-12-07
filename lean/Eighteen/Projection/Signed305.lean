module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(290003/400000), (3915201/2000000), (17298631/10000000)⟩],
    .empty⟩

theorem checked4270 : row4270.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3644971/5000000), (2425669/1250000), (17752703/10000000)⟩],
    .empty⟩

theorem checked4271 : row4271.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3601273/5000000), (18932537/10000000), (18122179/10000000)⟩],
    .empty⟩

theorem checked4272 : row4272.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3568417/5000000), (18475357/10000000), (18461981/10000000)⟩],
    .empty⟩

theorem checked4273 : row4273.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3619161/5000000), (17981697/10000000), (18719057/10000000)⟩],
    .empty⟩

theorem checked4274 : row4274.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3693751/5000000), (874679/500000), (18927263/10000000)⟩],
    .empty⟩

theorem checked4275 : row4275.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15159/20000), (17172699/10000000), (9641937/5000000)⟩],
    .empty⟩

theorem checked4276 : row4276.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7803761/10000000), (1696329/1000000), (2469341/1250000)⟩],
    .empty⟩

theorem checked4277 : row4277.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(399299/500000), (8350861/5000000), (20155329/10000000)⟩],
    .empty⟩

theorem checked4278 : row4278.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8151697/10000000), (16414357/10000000), (2050857/1000000)⟩],
    .empty⟩

theorem checked4279 : row4279.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(331969/400000), (8051163/5000000), (4162713/2000000)⟩],
    .empty⟩

theorem checked4280 : row4280.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1685429/2000000), (3941723/2500000), (21069617/10000000)⟩,
     ⟨(606989/1250000), (8354151/10000000), (1146611/1000000)⟩],
    .empty⟩

theorem checked4281 : row4281.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1706861/2000000), (3081891/2000000), (21276211/10000000)⟩,
     ⟨(60651/125000), (2022203/2500000), (283171/250000)⟩],
    .empty⟩

theorem checked4282 : row4282.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4283 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4271851/5000000), (300281/200000), (21300153/10000000)⟩],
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

end Sharp.Eighteen.Projection
