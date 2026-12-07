module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13800891/10000000), (263603/156250), (31121839/10000000)⟩],
    .empty⟩

theorem checked2282 : row2282.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(550373/400000), (4175839/2500000), (30935089/10000000)⟩],
    .empty⟩

theorem checked2283 : row2283.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(109947/80000), (16493731/10000000), (1922743/625000)⟩],
    .empty⟩

theorem checked2284 : row2284.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13693303/10000000), (16257841/10000000), (30564619/10000000)⟩],
    .empty⟩

theorem checked2285 : row2285.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6810379/5000000), (16006267/10000000), (30346039/10000000)⟩],
    .empty⟩

theorem checked2286 : row2286.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13591857/10000000), (3159621/2000000), (15078187/5000000)⟩],
    .empty⟩

theorem checked2287 : row2287.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6764787/5000000), (15567197/10000000), (29939683/10000000)⟩],
    .empty⟩

theorem checked2288 : row2288.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13446367/10000000), (7664397/5000000), (14852599/5000000)⟩],
    .empty⟩

theorem checked2289 : row2289.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13405079/10000000), (1891279/1250000), (14749247/5000000)⟩],
    .empty⟩

theorem checked2290 : row2290.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6665591/5000000), (46587/31250), (29265729/10000000)⟩],
    .empty⟩

theorem checked2291 : row2291.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1656707/1250000), (14686361/10000000), (14513981/5000000)⟩],
    .empty⟩

theorem checked2292 : row2292.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(102788/78125), (14452519/10000000), (28774003/10000000)⟩],
    .empty⟩

theorem checked2293 : row2293.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6509301/5000000), (177913/125000), (14209233/5000000)⟩],
    .empty⟩

theorem checked2294 : row2294.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6403361/5000000), (14037871/10000000), (27878259/10000000)⟩],
    .empty⟩

theorem checked2295 : row2295.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed163 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2282, checked2282⟩
  | ⟨1, _⟩ => ⟨row2283, checked2283⟩
  | ⟨2, _⟩ => ⟨row2284, checked2284⟩
  | ⟨3, _⟩ => ⟨row2285, checked2285⟩
  | ⟨4, _⟩ => ⟨row2286, checked2286⟩
  | ⟨5, _⟩ => ⟨row2287, checked2287⟩
  | ⟨6, _⟩ => ⟨row2288, checked2288⟩
  | ⟨7, _⟩ => ⟨row2289, checked2289⟩
  | ⟨8, _⟩ => ⟨row2290, checked2290⟩
  | ⟨9, _⟩ => ⟨row2291, checked2291⟩
  | ⟨10, _⟩ => ⟨row2292, checked2292⟩
  | ⟨11, _⟩ => ⟨row2293, checked2293⟩
  | ⟨12, _⟩ => ⟨row2294, checked2294⟩
  | ⟨13, _⟩ => ⟨row2295, checked2295⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
