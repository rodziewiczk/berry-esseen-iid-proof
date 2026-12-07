module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(252599/312500), (17205331/10000000), (24361187/10000000)⟩],
    .empty⟩

theorem checked2352 : row2352.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1014253/1250000), (16909901/10000000), (24296283/10000000)⟩],
    .empty⟩

theorem checked2353 : row2353.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4068511/5000000), (16562843/10000000), (24210651/10000000)⟩],
    .empty⟩

theorem checked2354 : row2354.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(63527/78125), (8095813/5000000), (12042333/5000000)⟩],
    .empty⟩

theorem checked2355 : row2355.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8138567/10000000), (3168843/2000000), (23959817/10000000)⟩],
    .empty⟩

theorem checked2356 : row2356.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8102683/10000000), (15456621/10000000), (11891093/5000000)⟩],
    .empty⟩

theorem checked2357 : row2357.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8073657/10000000), (3771643/2500000), (2950151/1250000)⟩],
    .empty⟩

theorem checked2358 : row2358.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(803697/1000000), (1471749/1000000), (23403209/10000000)⟩],
    .empty⟩

theorem checked2359 : row2359.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8012623/10000000), (2876617/2000000), (23207943/10000000)⟩],
    .empty⟩

theorem checked2360 : row2360.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(794741/1000000), (7007759/5000000), (4592929/2000000)⟩],
    .empty⟩

theorem checked2361 : row2361.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1972069/2500000), (13664053/10000000), (22718941/10000000)⟩],
    .empty⟩

theorem checked2362 : row2362.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7809917/10000000), (2660147/2000000), (4489387/2000000)⟩],
    .empty⟩

theorem checked2363 : row2363.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1934201/2500000), (323817/250000), (2217241/1000000)⟩],
    .empty⟩

theorem checked2364 : row2364.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(752967/1000000), (12606709/10000000), (21538047/10000000)⟩],
    .empty⟩

theorem checked2365 : row2365.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed168 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2352, checked2352⟩
  | ⟨1, _⟩ => ⟨row2353, checked2353⟩
  | ⟨2, _⟩ => ⟨row2354, checked2354⟩
  | ⟨3, _⟩ => ⟨row2355, checked2355⟩
  | ⟨4, _⟩ => ⟨row2356, checked2356⟩
  | ⟨5, _⟩ => ⟨row2357, checked2357⟩
  | ⟨6, _⟩ => ⟨row2358, checked2358⟩
  | ⟨7, _⟩ => ⟨row2359, checked2359⟩
  | ⟨8, _⟩ => ⟨row2360, checked2360⟩
  | ⟨9, _⟩ => ⟨row2361, checked2361⟩
  | ⟨10, _⟩ => ⟨row2362, checked2362⟩
  | ⟨11, _⟩ => ⟨row2363, checked2363⟩
  | ⟨12, _⟩ => ⟨row2364, checked2364⟩
  | ⟨13, _⟩ => ⟨row2365, checked2365⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
