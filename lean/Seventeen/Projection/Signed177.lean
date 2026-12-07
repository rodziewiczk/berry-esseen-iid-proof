module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2593901/5000000), (674317/400000), (2807639/2000000)⟩],
    .empty⟩

theorem checked2478 : row2478.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1040311/2000000), (16736769/10000000), (2861509/2000000)⟩],
    .empty⟩

theorem checked2479 : row2479.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(514167/1000000), (1640449/1000000), (2906703/2000000)⟩],
    .empty⟩

theorem checked2480 : row2480.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2528411/5000000), (501313/312500), (459609/312500)⟩],
    .empty⟩

theorem checked2481 : row2481.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(499287/1000000), (3140181/2000000), (14882981/10000000)⟩],
    .empty⟩

theorem checked2482 : row2482.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4932811/10000000), (15371949/10000000), (3759661/2500000)⟩],
    .empty⟩

theorem checked2483 : row2483.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4966717/10000000), (15258419/10000000), (15401157/10000000)⟩],
    .empty⟩

theorem checked2484 : row2484.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1013483/2000000), (3771999/2500000), (15698329/10000000)⟩],
    .empty⟩

theorem checked2485 : row2485.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(645457/1250000), (7452409/5000000), (499181/312500)⟩],
    .empty⟩

theorem checked2486 : row2486.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5254807/10000000), (3677319/2500000), (3245409/2000000)⟩],
    .empty⟩

theorem checked2487 : row2487.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5340293/10000000), (2900359/2000000), (16457657/10000000)⟩,
     ⟨(402029/1250000), (1502193/2000000), (9198849/10000000)⟩],
    .empty⟩

theorem checked2488 : row2488.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2709801/5000000), (14282833/10000000), (8332633/5000000)⟩,
     ⟨(1620661/5000000), (1469901/2000000), (9195523/10000000)⟩],
    .empty⟩

theorem checked2489 : row2489.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2746141/5000000), (7026441/5000000), (4212393/2500000)⟩,
     ⟨(1631307/5000000), (1796333/2500000), (9177097/10000000)⟩],
    .empty⟩

theorem checked2490 : row2490.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2491 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1380029/2500000), (1726559/1250000), (8446073/5000000)⟩],
    .empty⟩

theorem checked2491 : row2491.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed177 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2478, checked2478⟩
  | ⟨1, _⟩ => ⟨row2479, checked2479⟩
  | ⟨2, _⟩ => ⟨row2480, checked2480⟩
  | ⟨3, _⟩ => ⟨row2481, checked2481⟩
  | ⟨4, _⟩ => ⟨row2482, checked2482⟩
  | ⟨5, _⟩ => ⟨row2483, checked2483⟩
  | ⟨6, _⟩ => ⟨row2484, checked2484⟩
  | ⟨7, _⟩ => ⟨row2485, checked2485⟩
  | ⟨8, _⟩ => ⟨row2486, checked2486⟩
  | ⟨9, _⟩ => ⟨row2487, checked2487⟩
  | ⟨10, _⟩ => ⟨row2488, checked2488⟩
  | ⟨11, _⟩ => ⟨row2489, checked2489⟩
  | ⟨12, _⟩ => ⟨row2490, checked2490⟩
  | ⟨13, _⟩ => ⟨row2491, checked2491⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
