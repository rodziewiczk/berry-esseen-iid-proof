module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12810813/10000000), (3074697/2000000), (17128057/5000000)⟩],
    .empty⟩

theorem checked2240 : row2240.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row2241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12795601/10000000), (3838417/2500000), (34158769/10000000)⟩],
    .empty⟩

theorem checked2241 : row2241.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1277979/1000000), (15332667/10000000), (8515127/2500000)⟩],
    .empty⟩

theorem checked2242 : row2242.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row2243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6372099/5000000), (1527347/1000000), (33944959/10000000)⟩],
    .empty⟩

theorem checked2243 : row2243.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row2244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3181801/2500000), (15201023/10000000), (33844917/10000000)⟩],
    .empty⟩

theorem checked2244 : row2244.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row2245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(101677/80000), (47277/31250), (33743991/10000000)⟩],
    .empty⟩

theorem checked2245 : row2245.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row2246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3172867/2500000), (7528163/5000000), (16821097/5000000)⟩],
    .empty⟩

theorem checked2246 : row2246.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row2247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3160697/2500000), (7476821/5000000), (3351403/1000000)⟩],
    .empty⟩

theorem checked2247 : row2247.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row2248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(98621/78125), (595261/400000), (33410541/10000000)⟩],
    .empty⟩

theorem checked2248 : row2248.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row2249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1575453/1250000), (2961897/2000000), (33306211/10000000)⟩],
    .empty⟩

theorem checked2249 : row2249.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row2250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6269479/5000000), (919903/625000), (33125443/10000000)⟩],
    .empty⟩

theorem checked2250 : row2250.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row2251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6234011/5000000), (14646603/10000000), (6580389/2000000)⟩],
    .empty⟩

theorem checked2251 : row2251.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row2252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(619827/500000), (7287421/5000000), (32677147/10000000)⟩],
    .empty⟩

theorem checked2252 : row2252.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row2253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6148029/5000000), (14474479/10000000), (32426641/10000000)⟩],
    .empty⟩

theorem checked2253 : row2253.check Seed.band05.val.rho (Seed.band05.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed160 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2240, checked2240⟩
  | ⟨1, _⟩ => ⟨row2241, checked2241⟩
  | ⟨2, _⟩ => ⟨row2242, checked2242⟩
  | ⟨3, _⟩ => ⟨row2243, checked2243⟩
  | ⟨4, _⟩ => ⟨row2244, checked2244⟩
  | ⟨5, _⟩ => ⟨row2245, checked2245⟩
  | ⟨6, _⟩ => ⟨row2246, checked2246⟩
  | ⟨7, _⟩ => ⟨row2247, checked2247⟩
  | ⟨8, _⟩ => ⟨row2248, checked2248⟩
  | ⟨9, _⟩ => ⟨row2249, checked2249⟩
  | ⟨10, _⟩ => ⟨row2250, checked2250⟩
  | ⟨11, _⟩ => ⟨row2251, checked2251⟩
  | ⟨12, _⟩ => ⟨row2252, checked2252⟩
  | ⟨13, _⟩ => ⟨row2253, checked2253⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
