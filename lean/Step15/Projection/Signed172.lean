module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1840161/2500000), (17329217/10000000), (19519267/10000000)⟩],
    .empty⟩

theorem checked2408 : row2408.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3714707/5000000), (17037651/10000000), (9802251/5000000)⟩],
    .empty⟩

theorem checked2409 : row2409.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3745029/5000000), (16653551/10000000), (4915529/2500000)⟩],
    .empty⟩

theorem checked2410 : row2410.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1885503/2500000), (813353/500000), (9846407/5000000)⟩],
    .empty⟩

theorem checked2411 : row2411.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(948101/1250000), (7939291/5000000), (9848663/5000000)⟩],
    .empty⟩

theorem checked2412 : row2412.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7618069/10000000), (15488519/10000000), (19676403/10000000)⟩],
    .empty⟩

theorem checked2413 : row2413.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7641507/10000000), (603891/400000), (19630809/10000000)⟩],
    .empty⟩

theorem checked2414 : row2414.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1901199/2500000), (7328027/5000000), (3903543/2000000)⟩],
    .empty⟩

theorem checked2415 : row2415.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(190201/250000), (1782953/1250000), (9712697/5000000)⟩],
    .empty⟩

theorem checked2416 : row2416.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3785511/5000000), (6920791/5000000), (964241/500000)⟩],
    .empty⟩

theorem checked2417 : row2417.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3776911/5000000), (1682681/1250000), (19148617/10000000)⟩,
     ⟨(917313/2000000), (242589/312500), (5499061/5000000)⟩],
    .empty⟩

theorem checked2418 : row2418.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(937091/1250000), (13057371/10000000), (18966133/10000000)⟩,
     ⟨(1135657/2500000), (7518173/10000000), (10865651/10000000)⟩],
    .empty⟩

theorem checked2419 : row2419.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2420 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(232847/312500), (793241/625000), (4701821/2500000)⟩],
    .empty⟩

theorem checked2420 : row2420.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2421 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3684027/5000000), (3111281/2500000), (14889/8000)⟩],
    .empty⟩

theorem checked2421 : row2421.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed172 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2408, checked2408⟩
  | ⟨1, _⟩ => ⟨row2409, checked2409⟩
  | ⟨2, _⟩ => ⟨row2410, checked2410⟩
  | ⟨3, _⟩ => ⟨row2411, checked2411⟩
  | ⟨4, _⟩ => ⟨row2412, checked2412⟩
  | ⟨5, _⟩ => ⟨row2413, checked2413⟩
  | ⟨6, _⟩ => ⟨row2414, checked2414⟩
  | ⟨7, _⟩ => ⟨row2415, checked2415⟩
  | ⟨8, _⟩ => ⟨row2416, checked2416⟩
  | ⟨9, _⟩ => ⟨row2417, checked2417⟩
  | ⟨10, _⟩ => ⟨row2418, checked2418⟩
  | ⟨11, _⟩ => ⟨row2419, checked2419⟩
  | ⟨12, _⟩ => ⟨row2420, checked2420⟩
  | ⟨13, _⟩ => ⟨row2421, checked2421⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
