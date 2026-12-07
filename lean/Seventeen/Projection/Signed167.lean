module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1164613/1250000), (17307353/10000000), (25797639/10000000)⟩],
    .empty⟩

theorem checked2338 : row2338.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4669611/5000000), (851269/500000), (6423917/2500000)⟩],
    .empty⟩

theorem checked2339 : row2339.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9330331/10000000), (2083663/1250000), (25554587/10000000)⟩],
    .empty⟩

theorem checked2340 : row2340.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9336797/10000000), (3267683/2000000), (6354363/2500000)⟩],
    .empty⟩

theorem checked2341 : row2341.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(290507/312500), (3991509/2500000), (12614211/5000000)⟩],
    .empty⟩

theorem checked2342 : row2342.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9286919/10000000), (15636157/10000000), (25058561/10000000)⟩],
    .empty⟩

theorem checked2343 : row2343.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9246969/10000000), (15282667/10000000), (24852743/10000000)⟩],
    .empty⟩

theorem checked2344 : row2344.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9199549/10000000), (14930451/10000000), (769757/312500)⟩],
    .empty⟩

theorem checked2345 : row2345.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2282501/2500000), (14575009/10000000), (1524027/625000)⟩],
    .empty⟩

theorem checked2346 : row2346.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9068043/10000000), (14239027/10000000), (965443/400000)⟩],
    .empty⟩

theorem checked2347 : row2347.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4492771/5000000), (13890697/10000000), (11931297/5000000)⟩],
    .empty⟩

theorem checked2348 : row2348.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8909719/10000000), (13557907/10000000), (2948543/1250000)⟩],
    .empty⟩

theorem checked2349 : row2349.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1103409/1250000), (13227009/10000000), (23301851/10000000)⟩],
    .empty⟩

theorem checked2350 : row2350.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4288807/5000000), (3221417/2500000), (22620073/10000000)⟩],
    .empty⟩

theorem checked2351 : row2351.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed167 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2338, checked2338⟩
  | ⟨1, _⟩ => ⟨row2339, checked2339⟩
  | ⟨2, _⟩ => ⟨row2340, checked2340⟩
  | ⟨3, _⟩ => ⟨row2341, checked2341⟩
  | ⟨4, _⟩ => ⟨row2342, checked2342⟩
  | ⟨5, _⟩ => ⟨row2343, checked2343⟩
  | ⟨6, _⟩ => ⟨row2344, checked2344⟩
  | ⟨7, _⟩ => ⟨row2345, checked2345⟩
  | ⟨8, _⟩ => ⟨row2346, checked2346⟩
  | ⟨9, _⟩ => ⟨row2347, checked2347⟩
  | ⟨10, _⟩ => ⟨row2348, checked2348⟩
  | ⟨11, _⟩ => ⟨row2349, checked2349⟩
  | ⟨12, _⟩ => ⟨row2350, checked2350⟩
  | ⟨13, _⟩ => ⟨row2351, checked2351⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
