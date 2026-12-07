module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2780103/2500000), (8245141/5000000), (30796947/10000000)⟩],
    .empty⟩

theorem checked2282 : row2282.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11087311/10000000), (16332329/10000000), (7652197/2500000)⟩],
    .empty⟩

theorem checked2283 : row2283.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11050587/10000000), (16102131/10000000), (30414001/10000000)⟩],
    .empty⟩

theorem checked2284 : row2284.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11030189/10000000), (15894497/10000000), (30230463/10000000)⟩],
    .empty⟩

theorem checked2285 : row2285.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(342901/312500), (782541/500000), (7502723/2500000)⟩],
    .empty⟩

theorem checked2286 : row2286.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(273627/250000), (15451647/10000000), (29814547/10000000)⟩],
    .empty⟩

theorem checked2287 : row2287.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(544701/500000), (15232801/10000000), (14797301/5000000)⟩],
    .empty⟩

theorem checked2288 : row2288.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2165497/2000000), (15001957/10000000), (29358167/10000000)⟩],
    .empty⟩

theorem checked2289 : row2289.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10769803/10000000), (14784593/10000000), (29126829/10000000)⟩],
    .empty⟩

theorem checked2290 : row2290.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10728101/10000000), (7294017/5000000), (903341/312500)⟩],
    .empty⟩

theorem checked2291 : row2291.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10663903/10000000), (1437211/1000000), (28664617/10000000)⟩],
    .empty⟩

theorem checked2292 : row2292.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10585713/10000000), (14145747/10000000), (28407547/10000000)⟩],
    .empty⟩

theorem checked2293 : row2293.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1308657/1250000), (13931717/10000000), (7010439/2500000)⟩],
    .empty⟩

theorem checked2294 : row2294.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(641307/625000), (13708589/10000000), (27464713/10000000)⟩],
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

end Sharp.Eighteen.Projection
