module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12765929/10000000), (16717669/10000000), (15494077/5000000)⟩],
    .empty⟩

theorem checked2282 : row2282.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(509033/400000), (8277933/5000000), (15398417/5000000)⟩],
    .empty⟩

theorem checked2283 : row2283.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1268167/1000000), (16321869/10000000), (15299479/5000000)⟩],
    .empty⟩

theorem checked2284 : row2284.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(316477/250000), (503539/312500), (3801841/1250000)⟩],
    .empty⟩

theorem checked2285 : row2285.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2518057/2000000), (15864631/10000000), (30191159/10000000)⟩],
    .empty⟩

theorem checked2286 : row2286.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2511877/2000000), (7828509/5000000), (14997093/5000000)⟩],
    .empty⟩

theorem checked2287 : row2287.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(390597/312500), (15433739/10000000), (595427/200000)⟩],
    .empty⟩

theorem checked2288 : row2288.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12419937/10000000), (3799539/2500000), (29531019/10000000)⟩],
    .empty⟩

theorem checked2289 : row2289.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6176119/5000000), (149773/100000), (29296909/10000000)⟩],
    .empty⟩

theorem checked2290 : row2290.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6152779/5000000), (14779809/10000000), (7269119/2500000)⟩],
    .empty⟩

theorem checked2291 : row2291.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12230519/10000000), (728021/500000), (225246/78125)⟩],
    .empty⟩

theorem checked2292 : row2292.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6069107/5000000), (7164677/5000000), (28570669/10000000)⟩],
    .empty⟩

theorem checked2293 : row2293.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(48017/40000), (14111917/10000000), (28202599/10000000)⟩],
    .empty⟩

theorem checked2294 : row2294.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11765073/10000000), (2776821/2000000), (6905677/2500000)⟩],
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

end Sharp.Step16.Projection
