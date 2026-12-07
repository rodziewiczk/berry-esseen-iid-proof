module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10437443/10000000), (1180493/625000), (699017/250000)⟩],
    .empty⟩

theorem checked3248 : row3248.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10453109/10000000), (18447381/10000000), (27795427/10000000)⟩],
    .empty⟩

theorem checked3249 : row3249.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10455359/10000000), (4496121/2500000), (27600731/10000000)⟩],
    .empty⟩

theorem checked3250 : row3250.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5233789/5000000), (548319/312500), (27397907/10000000)⟩],
    .empty⟩

theorem checked3251 : row3251.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2088021/2000000), (17082019/10000000), (27145671/10000000)⟩],
    .empty⟩

theorem checked3252 : row3252.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10396847/10000000), (16616791/10000000), (167911/62500)⟩],
    .empty⟩

theorem checked3253 : row3253.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2585133/2500000), (3230709/2000000), (26561517/10000000)⟩],
    .empty⟩

theorem checked3254 : row3254.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5134563/5000000), (3138357/2000000), (6558041/2500000)⟩],
    .empty⟩

theorem checked3255 : row3255.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5080733/5000000), (15224861/10000000), (25860957/10000000)⟩],
    .empty⟩

theorem checked3256 : row3256.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(80509/80000), (7390991/5000000), (5097403/2000000)⟩],
    .empty⟩

theorem checked3257 : row3257.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9954139/10000000), (14342119/10000000), (2509309/1000000)⟩],
    .empty⟩

theorem checked3258 : row3258.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9807413/10000000), (2776059/2000000), (1232929/500000)⟩],
    .empty⟩

theorem checked3259 : row3259.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4819837/5000000), (2682447/2000000), (3024677/1250000)⟩],
    .empty⟩

theorem checked3260 : row3260.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1160261/1250000), (405737/312500), (23243187/10000000)⟩],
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

end Sharp.Eighteen.Projection
