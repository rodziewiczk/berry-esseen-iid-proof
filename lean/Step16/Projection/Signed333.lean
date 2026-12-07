module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5429481/5000000), (4184143/2000000), (24089787/10000000)⟩],
    .empty⟩

theorem checked4662 : row4662.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5565793/5000000), (20464499/10000000), (24347051/10000000)⟩],
    .empty⟩

theorem checked4663 : row4663.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5664337/5000000), (3974667/2000000), (24483629/10000000)⟩],
    .empty⟩

theorem checked4664 : row4664.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11535261/10000000), (1930231/1000000), (983179/400000)⟩],
    .empty⟩

theorem checked4665 : row4665.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5837139/5000000), (18693613/10000000), (1229221/500000)⟩],
    .empty⟩

theorem checked4666 : row4666.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11781653/10000000), (18078487/10000000), (12264329/5000000)⟩],
    .empty⟩

theorem checked4667 : row4667.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11818877/10000000), (1742903/1000000), (1219507/500000)⟩],
    .empty⟩

theorem checked4668 : row4668.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11860333/10000000), (16805511/10000000), (24222679/10000000)⟩],
    .empty⟩

theorem checked4669 : row4669.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2365269/2000000), (8073503/5000000), (749251/312500)⟩],
    .empty⟩

theorem checked4670 : row4670.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1176579/1000000), (1551723/1000000), (23685873/10000000)⟩],
    .empty⟩

theorem checked4671 : row4671.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2359269/2000000), (15055891/10000000), (2951943/1250000)⟩],
    .empty⟩

theorem checked4672 : row4672.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11841907/10000000), (14672877/10000000), (5923899/2500000)⟩,
     ⟨(3374293/5000000), (8516991/10000000), (6677129/5000000)⟩],
    .empty⟩

theorem checked4673 : row4673.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4674 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5907869/5000000), (889949/625000), (5923701/2500000)⟩],
    .empty⟩

theorem checked4674 : row4674.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4675 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11577877/10000000), (6894023/5000000), (11660839/5000000)⟩],
    .empty⟩

theorem checked4675 : row4675.check Seed.band10.val.rho (Seed.band10.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed333 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4662, checked4662⟩
  | ⟨1, _⟩ => ⟨row4663, checked4663⟩
  | ⟨2, _⟩ => ⟨row4664, checked4664⟩
  | ⟨3, _⟩ => ⟨row4665, checked4665⟩
  | ⟨4, _⟩ => ⟨row4666, checked4666⟩
  | ⟨5, _⟩ => ⟨row4667, checked4667⟩
  | ⟨6, _⟩ => ⟨row4668, checked4668⟩
  | ⟨7, _⟩ => ⟨row4669, checked4669⟩
  | ⟨8, _⟩ => ⟨row4670, checked4670⟩
  | ⟨9, _⟩ => ⟨row4671, checked4671⟩
  | ⟨10, _⟩ => ⟨row4672, checked4672⟩
  | ⟨11, _⟩ => ⟨row4673, checked4673⟩
  | ⟨12, _⟩ => ⟨row4674, checked4674⟩
  | ⟨13, _⟩ => ⟨row4675, checked4675⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
