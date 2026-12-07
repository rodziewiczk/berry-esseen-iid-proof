module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(396509/500000), (9703717/5000000), (2438493/1250000)⟩],
    .empty⟩

theorem checked4242 : row4242.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(324953/400000), (19214063/10000000), (19861473/10000000)⟩],
    .empty⟩

theorem checked4243 : row4243.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8329689/10000000), (1870903/1000000), (503731/250000)⟩],
    .empty⟩

theorem checked4244 : row4244.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1703939/2000000), (18194067/10000000), (10187957/5000000)⟩],
    .empty⟩

theorem checked4245 : row4245.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8656059/10000000), (705617/400000), (4103101/2000000)⟩],
    .empty⟩

theorem checked4246 : row4246.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4405179/5000000), (2139079/1250000), (10314687/5000000)⟩],
    .empty⟩

theorem checked4247 : row4247.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4451617/5000000), (16545421/10000000), (10329191/5000000)⟩],
    .empty⟩

theorem checked4248 : row4248.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8972549/10000000), (15980987/10000000), (322439/156250)⟩],
    .empty⟩

theorem checked4249 : row4249.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(181727/200000), (311167/200000), (2595527/1250000)⟩],
    .empty⟩

theorem checked4250 : row4250.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9248099/10000000), (15258221/10000000), (657773/312500)⟩],
    .empty⟩

theorem checked4251 : row4251.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4675787/5000000), (14907399/10000000), (10628783/5000000)⟩],
    .empty⟩

theorem checked4252 : row4252.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9465337/10000000), (7286691/5000000), (2144193/1000000)⟩,
     ⟨(5070789/10000000), (241511/312500), (5745431/5000000)⟩],
    .empty⟩

theorem checked4253 : row4253.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4254 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9519087/10000000), (14190203/10000000), (1077517/500000)⟩],
    .empty⟩

theorem checked4254 : row4254.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4255 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9327661/10000000), (13785931/10000000), (10588097/5000000)⟩],
    .empty⟩

theorem checked4255 : row4255.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed303 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4242, checked4242⟩
  | ⟨1, _⟩ => ⟨row4243, checked4243⟩
  | ⟨2, _⟩ => ⟨row4244, checked4244⟩
  | ⟨3, _⟩ => ⟨row4245, checked4245⟩
  | ⟨4, _⟩ => ⟨row4246, checked4246⟩
  | ⟨5, _⟩ => ⟨row4247, checked4247⟩
  | ⟨6, _⟩ => ⟨row4248, checked4248⟩
  | ⟨7, _⟩ => ⟨row4249, checked4249⟩
  | ⟨8, _⟩ => ⟨row4250, checked4250⟩
  | ⟨9, _⟩ => ⟨row4251, checked4251⟩
  | ⟨10, _⟩ => ⟨row4252, checked4252⟩
  | ⟨11, _⟩ => ⟨row4253, checked4253⟩
  | ⟨12, _⟩ => ⟨row4254, checked4254⟩
  | ⟨13, _⟩ => ⟨row4255, checked4255⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
