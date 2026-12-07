module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(248919/400000), (17024233/10000000), (4807041/2500000)⟩],
    .empty⟩

theorem checked2408 : row2408.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row2409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6283467/10000000), (16733901/10000000), (603659/312500)⟩],
    .empty⟩

theorem checked2409 : row2409.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row2410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3168399/5000000), (8175221/5000000), (19378187/10000000)⟩],
    .empty⟩

theorem checked2410 : row2410.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row2411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(255299/400000), (15964553/10000000), (2426521/1250000)⟩],
    .empty⟩

theorem checked2411 : row2411.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row2412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1605023/2500000), (3115329/2000000), (3883953/2000000)⟩],
    .empty⟩

theorem checked2412 : row2412.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row2413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6449323/10000000), (1898391/1250000), (4850433/2500000)⟩],
    .empty⟩

theorem checked2413 : row2413.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row2414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6469917/10000000), (7398207/5000000), (19358837/10000000)⟩],
    .empty⟩

theorem checked2414 : row2414.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row2415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6442569/10000000), (14360241/10000000), (19252483/10000000)⟩],
    .empty⟩

theorem checked2415 : row2415.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row2416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(322271/500000), (13968321/10000000), (9581233/5000000)⟩],
    .empty⟩

theorem checked2416 : row2416.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row2417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6416431/10000000), (6779259/5000000), (19027121/10000000)⟩],
    .empty⟩

theorem checked2417 : row2417.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row2418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6401333/10000000), (6590889/5000000), (18892859/10000000)⟩],
    .empty⟩

theorem checked2418 : row2418.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row2419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1588671/2500000), (1597699/1250000), (18715191/10000000)⟩],
    .empty⟩

theorem checked2419 : row2419.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row2420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7899/12500), (12421309/10000000), (4640519/2500000)⟩],
    .empty⟩

theorem checked2420 : row2420.check Seed.band05.val.rho (Seed.band05.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row2421 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6249373/10000000), (12177331/10000000), (574001/312500)⟩],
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

end Sharp.Seventeen.Projection
