module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1119829/1000000), (2378319/1250000), (28088499/10000000)⟩],
    .empty⟩

theorem checked3248 : row3248.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2804729/2500000), (18576911/10000000), (5586747/2000000)⟩],
    .empty⟩

theorem checked3249 : row3249.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11226197/10000000), (18112009/10000000), (27750611/10000000)⟩],
    .empty⟩

theorem checked3250 : row3250.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5623083/5000000), (3534643/2000000), (27561287/10000000)⟩],
    .empty⟩

theorem checked3251 : row3251.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5611369/5000000), (17207097/10000000), (6830487/2500000)⟩],
    .empty⟩

theorem checked3252 : row3252.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(559127/500000), (4184909/2500000), (13527623/5000000)⟩],
    .empty⟩

theorem checked3253 : row3253.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11129159/10000000), (813727/500000), (26765051/10000000)⟩],
    .empty⟩

theorem checked3254 : row3254.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11059667/10000000), (1976153/1250000), (26449987/10000000)⟩],
    .empty⟩

theorem checked3255 : row3255.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10977467/10000000), (307217/200000), (26113557/10000000)⟩],
    .empty⟩

theorem checked3256 : row3256.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1360181/1250000), (2983401/2000000), (12877823/5000000)⟩],
    .empty⟩

theorem checked3257 : row3257.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(214887/200000), (14449921/10000000), (25355817/10000000)⟩],
    .empty⟩

theorem checked3258 : row3258.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5306277/5000000), (14001947/10000000), (24950633/10000000)⟩],
    .empty⟩

theorem checked3259 : row3259.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10456613/10000000), (13546161/10000000), (12258889/5000000)⟩],
    .empty⟩

theorem checked3260 : row3260.check Seed.band07.val.rho (Seed.band07.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2009631/2000000), (6539357/5000000), (1472891/625000)⟩],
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

end Sharp.Seventeen.Projection
