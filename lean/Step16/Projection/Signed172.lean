module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6742119/10000000), (4290663/2500000), (19360229/10000000)⟩],
    .empty⟩

theorem checked2408 : row2408.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6806483/10000000), (8435881/5000000), (19447471/10000000)⟩],
    .empty⟩

theorem checked2409 : row2409.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1715809/2500000), (3297603/2000000), (19506981/10000000)⟩],
    .empty⟩

theorem checked2410 : row2410.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6911849/10000000), (503183/312500), (2442433/1250000)⟩],
    .empty⟩

theorem checked2411 : row2411.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(434493/625000), (15713691/10000000), (9772827/5000000)⟩],
    .empty⟩

theorem checked2412 : row2412.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6983003/10000000), (15323929/10000000), (9763151/5000000)⟩],
    .empty⟩

theorem checked2413 : row2413.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(54726/78125), (933311/625000), (779287/400000)⟩],
    .empty⟩

theorem checked2414 : row2414.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(34867/50000), (7247221/5000000), (19372697/10000000)⟩],
    .empty⟩

theorem checked2415 : row2415.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1395287/2000000), (14102291/10000000), (4820407/2500000)⟩],
    .empty⟩

theorem checked2416 : row2416.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6943853/10000000), (13685593/10000000), (19143879/10000000)⟩],
    .empty⟩

theorem checked2417 : row2417.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6927773/10000000), (13308581/10000000), (19008729/10000000)⟩],
    .empty⟩

theorem checked2418 : row2418.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6876401/10000000), (3226649/2500000), (9414423/5000000)⟩],
    .empty⟩

theorem checked2419 : row2419.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6836363/10000000), (1254387/1000000), (1867307/1000000)⟩],
    .empty⟩

theorem checked2420 : row2420.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2421 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(13521/20000), (1537327/1250000), (3695621/2000000)⟩],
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

end Sharp.Step16.Projection
