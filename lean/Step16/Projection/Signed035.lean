module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6058397/10000000), (1358181/1000000), (9884079/5000000)⟩],
    .empty⟩

theorem checked490 : row490.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1212159/2000000), (271279/200000), (790109/400000)⟩],
    .empty⟩

theorem checked491 : row491.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6041827/10000000), (168541/125000), (19711949/10000000)⟩],
    .empty⟩

theorem checked492 : row492.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(188857/312500), (13396451/10000000), (19693941/10000000)⟩],
    .empty⟩

theorem checked493 : row493.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(302231/500000), (6654869/5000000), (19674639/10000000)⟩],
    .empty⟩

theorem checked494 : row494.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1511353/2500000), (3305787/2500000), (19654053/10000000)⟩],
    .empty⟩

theorem checked495 : row495.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(30229/50000), (13136683/10000000), (306753/156250)⟩],
    .empty⟩

theorem checked496 : row496.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3022891/5000000), (13050347/10000000), (4902267/2500000)⟩],
    .empty⟩

theorem checked497 : row497.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6045359/10000000), (2592829/2000000), (1958469/1000000)⟩],
    .empty⟩

theorem checked498 : row498.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1504443/2500000), (100339/78125), (1952869/1000000)⟩],
    .empty⟩

theorem checked499 : row499.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(752067/1250000), (1595147/1250000), (19501879/10000000)⟩],
    .empty⟩

theorem checked500 : row500.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6014893/10000000), (6339537/5000000), (4868461/2500000)⟩],
    .empty⟩

theorem checked501 : row501.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5994189/10000000), (393659/312500), (19380057/10000000)⟩],
    .empty⟩

theorem checked502 : row502.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5963609/10000000), (6257611/5000000), (19252081/10000000)⟩],
    .empty⟩

theorem checked503 : row503.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed035 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row490, checked490⟩
  | ⟨1, _⟩ => ⟨row491, checked491⟩
  | ⟨2, _⟩ => ⟨row492, checked492⟩
  | ⟨3, _⟩ => ⟨row493, checked493⟩
  | ⟨4, _⟩ => ⟨row494, checked494⟩
  | ⟨5, _⟩ => ⟨row495, checked495⟩
  | ⟨6, _⟩ => ⟨row496, checked496⟩
  | ⟨7, _⟩ => ⟨row497, checked497⟩
  | ⟨8, _⟩ => ⟨row498, checked498⟩
  | ⟨9, _⟩ => ⟨row499, checked499⟩
  | ⟨10, _⟩ => ⟨row500, checked500⟩
  | ⟨11, _⟩ => ⟨row501, checked501⟩
  | ⟨12, _⟩ => ⟨row502, checked502⟩
  | ⟨13, _⟩ => ⟨row503, checked503⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
