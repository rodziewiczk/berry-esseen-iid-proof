module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10145903/10000000), (3523087/2000000), (4944991/2000000)⟩],
    .empty⟩

theorem checked2352 : row2352.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10183511/10000000), (1082381/625000), (1541047/625000)⟩],
    .empty⟩

theorem checked2353 : row2353.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10211657/10000000), (16969383/10000000), (12284003/5000000)⟩],
    .empty⟩

theorem checked2354 : row2354.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5099817/5000000), (8295859/5000000), (4886963/2000000)⟩],
    .empty⟩

theorem checked2355 : row2355.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10208629/10000000), (16242657/10000000), (12153613/5000000)⟩],
    .empty⟩

theorem checked2356 : row2356.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5078953/5000000), (7923511/5000000), (964853/400000)⟩],
    .empty⟩

theorem checked2357 : row2357.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2023541/2000000), (15470631/10000000), (5983461/2500000)⟩],
    .empty⟩

theorem checked2358 : row2358.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10068313/10000000), (3773811/2500000), (5932393/2500000)⟩],
    .empty⟩

theorem checked2359 : row2359.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10039309/10000000), (2949719/2000000), (94129/40000)⟩],
    .empty⟩

theorem checked2360 : row2360.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9953193/10000000), (3592319/2500000), (1164071/500000)⟩],
    .empty⟩

theorem checked2361 : row2361.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2469193/2500000), (3502929/2500000), (179922/78125)⟩,
     ⟨(328499/500000), (9008891/10000000), (3447817/2500000)⟩],
    .empty⟩

theorem checked2362 : row2362.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2443687/2500000), (6820203/5000000), (11375381/5000000)⟩,
     ⟨(3258983/5000000), (1097547/1250000), (3402583/2500000)⟩],
    .empty⟩

theorem checked2363 : row2363.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1936303/2000000), (13286261/10000000), (11235453/5000000)⟩,
     ⟨(6468587/10000000), (8554991/10000000), (13440693/10000000)⟩],
    .empty⟩

theorem checked2364 : row2364.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2365 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(147289/156250), (808387/625000), (2729199/1250000)⟩],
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

end Sharp.Step15.Projection
