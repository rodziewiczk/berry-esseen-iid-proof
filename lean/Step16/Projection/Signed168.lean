module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9345057/10000000), (3490601/2000000), (12290369/5000000)⟩],
    .empty⟩

theorem checked2352 : row2352.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9380107/10000000), (17156419/10000000), (6128459/2500000)⟩],
    .empty⟩

theorem checked2353 : row2353.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9406299/10000000), (8404179/5000000), (24426317/10000000)⟩],
    .empty⟩

theorem checked2354 : row2354.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4698499/5000000), (16433187/10000000), (24295933/10000000)⟩],
    .empty⟩

theorem checked2355 : row2355.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4702633/5000000), (4021193/2500000), (12084711/5000000)⟩],
    .empty⟩

theorem checked2356 : row2356.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1872097/2000000), (15692191/10000000), (5996673/2500000)⟩],
    .empty⟩

theorem checked2357 : row2357.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9324777/10000000), (15318251/10000000), (11900871/5000000)⟩],
    .empty⟩

theorem checked2358 : row2358.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2320113/2500000), (14945301/10000000), (2949989/1250000)⟩],
    .empty⟩

theorem checked2359 : row2359.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1850637/2000000), (3650277/2500000), (5850849/2500000)⟩],
    .empty⟩

theorem checked2360 : row2360.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2293823/2500000), (7114327/5000000), (23155443/10000000)⟩],
    .empty⟩

theorem checked2361 : row2361.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(455283/500000), (13873451/10000000), (4581251/2000000)⟩],
    .empty⟩

theorem checked2362 : row2362.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(90129/100000), (13505171/10000000), (4525953/2000000)⟩],
    .empty⟩

theorem checked2363 : row2363.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(55797/62500), (657669/500000), (22351979/10000000)⟩],
    .empty⟩

theorem checked2364 : row2364.check Seed.band05.val.rho (Seed.band05.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8690809/10000000), (12803671/10000000), (21715791/10000000)⟩],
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

end Sharp.Step16.Projection
