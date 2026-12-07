module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8666103/10000000), (17318151/10000000), (764411/312500)⟩],
    .empty⟩

theorem checked2352 : row2352.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4349461/5000000), (1063887/625000), (4879067/2000000)⟩],
    .empty⟩

theorem checked2353 : row2353.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8723413/10000000), (666987/400000), (607721/250000)⟩],
    .empty⟩

theorem checked2354 : row2354.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8716211/10000000), (254713/156250), (24180833/10000000)⟩],
    .empty⟩

theorem checked2355 : row2355.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4361929/5000000), (99711/62500), (24055223/10000000)⟩],
    .empty⟩

theorem checked2356 : row2356.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8683941/10000000), (3890959/2500000), (23875223/10000000)⟩],
    .empty⟩

theorem checked2357 : row2357.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4325947/5000000), (15191989/10000000), (11846209/5000000)⟩],
    .empty⟩

theorem checked2358 : row2358.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1722347/2000000), (14821121/10000000), (23492657/10000000)⟩],
    .empty⟩

theorem checked2359 : row2359.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(858601/1000000), (14482237/10000000), (23296817/10000000)⟩],
    .empty⟩

theorem checked2360 : row2360.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4257493/5000000), (7056193/5000000), (2881419/1250000)⟩],
    .empty⟩

theorem checked2361 : row2361.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2112759/2500000), (6879597/5000000), (5701011/2500000)⟩],
    .empty⟩

theorem checked2362 : row2362.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4183029/5000000), (3348389/2500000), (5632487/2500000)⟩],
    .empty⟩

theorem checked2363 : row2363.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4143649/5000000), (203809/156250), (22253921/10000000)⟩],
    .empty⟩

theorem checked2364 : row2364.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2016597/2500000), (12696079/10000000), (5404677/2500000)⟩],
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

end Sharp.Seventeen.Projection
