module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8078721/5000000), (5183323/2500000), (4176891/1250000)⟩],
    .empty⟩

theorem checked4130 : row4130.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4039117/2500000), (20202689/10000000), (16546363/5000000)⟩],
    .empty⟩

theorem checked4131 : row4131.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4032599/2500000), (19670659/10000000), (32737071/10000000)⟩],
    .empty⟩

theorem checked4132 : row4132.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4133 : ProjectionRecord :=
  ⟨.defect,
    [⟨(643021/400000), (4783663/2500000), (1010857/312500)⟩],
    .empty⟩

theorem checked4133 : row4133.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15961617/10000000), (1857103/1000000), (6381189/2000000)⟩],
    .empty⟩

theorem checked4134 : row4134.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19829/12500), (144313/80000), (1966361/625000)⟩],
    .empty⟩

theorem checked4135 : row4135.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15704193/10000000), (17478807/10000000), (1548371/500000)⟩],
    .empty⟩

theorem checked4136 : row4136.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15561027/10000000), (2118929/1250000), (30472451/10000000)⟩],
    .empty⟩

theorem checked4137 : row4137.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7680073/5000000), (4103949/2500000), (29931157/10000000)⟩],
    .empty⟩

theorem checked4138 : row4138.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(946261/625000), (15883557/10000000), (917773/312500)⟩],
    .empty⟩

theorem checked4139 : row4139.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(186277/125000), (3838831/2500000), (28786463/10000000)⟩],
    .empty⟩

theorem checked4140 : row4140.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7324759/5000000), (7416717/5000000), (1409351/500000)⟩],
    .empty⟩

theorem checked4141 : row4141.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7173677/5000000), (3578721/2500000), (27514391/10000000)⟩],
    .empty⟩

theorem checked4142 : row4142.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3412591/2500000), (68897/50000), (2618203/1000000)⟩],
    .empty⟩

theorem checked4143 : row4143.check Seed.band09.val.rho (Seed.band09.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed295 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4130, checked4130⟩
  | ⟨1, _⟩ => ⟨row4131, checked4131⟩
  | ⟨2, _⟩ => ⟨row4132, checked4132⟩
  | ⟨3, _⟩ => ⟨row4133, checked4133⟩
  | ⟨4, _⟩ => ⟨row4134, checked4134⟩
  | ⟨5, _⟩ => ⟨row4135, checked4135⟩
  | ⟨6, _⟩ => ⟨row4136, checked4136⟩
  | ⟨7, _⟩ => ⟨row4137, checked4137⟩
  | ⟨8, _⟩ => ⟨row4138, checked4138⟩
  | ⟨9, _⟩ => ⟨row4139, checked4139⟩
  | ⟨10, _⟩ => ⟨row4140, checked4140⟩
  | ⟨11, _⟩ => ⟨row4141, checked4141⟩
  | ⟨12, _⟩ => ⟨row4142, checked4142⟩
  | ⟨13, _⟩ => ⟨row4143, checked4143⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
