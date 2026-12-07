module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9298329/10000000), (20030981/10000000), (1111003/625000)⟩],
    .empty⟩

theorem checked4270 : row4270.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row4271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(936353/1000000), (19866863/10000000), (364621/200000)⟩],
    .empty⟩

theorem checked4271 : row4271.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row4272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2316453/2500000), (1939723/1000000), (4648817/2500000)⟩],
    .empty⟩

theorem checked4272 : row4272.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row4273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9203659/10000000), (757991/400000), (18936541/10000000)⟩],
    .empty⟩

theorem checked4273 : row4273.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row4274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(233007/250000), (1153731/625000), (9594557/5000000)⟩],
    .empty⟩

theorem checked4274 : row4274.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row4275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(594357/625000), (4494207/2500000), (484871/250000)⟩],
    .empty⟩

theorem checked4275 : row4275.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row4276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1948433/2000000), (8828179/5000000), (19744581/10000000)⟩],
    .empty⟩

theorem checked4276 : row4276.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row4277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10020863/10000000), (136361/78125), (20215257/10000000)⟩],
    .empty⟩

theorem checked4277 : row4277.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row4278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1280141/1250000), (8597589/5000000), (2576429/1250000)⟩,
     ⟨(1214047/2000000), (2370893/2500000), (12221211/10000000)⟩],
    .empty⟩

theorem checked4278 : row4278.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row4279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1305177/1250000), (3382083/2000000), (20960677/10000000)⟩,
     ⟨(6152063/10000000), (9241009/10000000), (12287009/10000000)⟩],
    .empty⟩

theorem checked4279 : row4279.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row4280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10619691/10000000), (16601017/10000000), (21262103/10000000)⟩,
     ⟨(247813/400000), (2247109/2500000), (3064637/2500000)⟩],
    .empty⟩

theorem checked4280 : row4280.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row4281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5387121/5000000), (8134103/5000000), (10757507/5000000)⟩,
     ⟨(6222627/10000000), (872703/1000000), (609691/500000)⟩],
    .empty⟩

theorem checked4281 : row4281.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row4282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2725921/2500000), (3182667/2000000), (5429723/2500000)⟩,
     ⟨(31167/50000), (8458073/10000000), (12091189/10000000)⟩],
    .empty⟩

theorem checked4282 : row4282.check Seed.band09.val.rho (Seed.band09.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row4283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5453759/5000000), (15506693/10000000), (21737233/10000000)⟩,
     ⟨(3070083/5000000), (2042893/2500000), (586231/500000)⟩],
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

end Sharp.Step15.Projection
