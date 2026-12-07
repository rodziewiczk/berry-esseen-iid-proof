module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12076689/10000000), (19182487/10000000), (3527943/1250000)⟩],
    .empty⟩

theorem checked3248 : row3248.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12096273/10000000), (9364893/5000000), (219261/78125)⟩],
    .empty⟩

theorem checked3249 : row3249.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(484089/400000), (4565591/2500000), (27879459/10000000)⟩],
    .empty⟩

theorem checked3250 : row3250.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1515473/1250000), (17822727/10000000), (346111/125000)⟩],
    .empty⟩

theorem checked3251 : row3251.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3024269/2500000), (17354133/10000000), (6861737/2500000)⟩],
    .empty⟩

theorem checked3252 : row3252.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12052029/10000000), (16883783/10000000), (5435481/2000000)⟩],
    .empty⟩

theorem checked3253 : row3253.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5996733/5000000), (13133/8000), (13442423/5000000)⟩],
    .empty⟩

theorem checked3254 : row3254.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1191729/1000000), (15948103/10000000), (13283591/5000000)⟩],
    .empty⟩

theorem checked3255 : row3255.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5914031/5000000), (7746171/5000000), (6557147/2500000)⟩],
    .empty⟩

theorem checked3256 : row3256.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(93793/80000), (188077/125000), (25868601/10000000)⟩],
    .empty⟩

theorem checked3257 : row3257.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11574087/10000000), (1821863/1250000), (5093033/2000000)⟩],
    .empty⟩

theorem checked3258 : row3258.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11425593/10000000), (14119147/10000000), (25053423/10000000)⟩],
    .empty⟩

theorem checked3259 : row3259.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11256141/10000000), (1707461/1250000), (6154391/2500000)⟩],
    .empty⟩

theorem checked3260 : row3260.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5408647/5000000), (13188169/10000000), (11831861/5000000)⟩],
    .empty⟩

theorem checked3261 : row3261.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed232 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3248, checked3248⟩
  | ⟨1, _⟩ => ⟨row3249, checked3249⟩
  | ⟨2, _⟩ => ⟨row3250, checked3250⟩
  | ⟨3, _⟩ => ⟨row3251, checked3251⟩
  | ⟨4, _⟩ => ⟨row3252, checked3252⟩
  | ⟨5, _⟩ => ⟨row3253, checked3253⟩
  | ⟨6, _⟩ => ⟨row3254, checked3254⟩
  | ⟨7, _⟩ => ⟨row3255, checked3255⟩
  | ⟨8, _⟩ => ⟨row3256, checked3256⟩
  | ⟨9, _⟩ => ⟨row3257, checked3257⟩
  | ⟨10, _⟩ => ⟨row3258, checked3258⟩
  | ⟨11, _⟩ => ⟨row3259, checked3259⟩
  | ⟨12, _⟩ => ⟨row3260, checked3260⟩
  | ⟨13, _⟩ => ⟨row3261, checked3261⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
