module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(378927/625000), (69861/40000), (6912619/5000000)⟩],
    .empty⟩

theorem checked2492 : row2492.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6083821/10000000), (4339189/2500000), (1761887/1250000)⟩],
    .empty⟩

theorem checked2493 : row2493.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6018789/10000000), (8513817/5000000), (14323877/10000000)⟩],
    .empty⟩

theorem checked2494 : row2494.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5927033/10000000), (16673103/10000000), (7251091/5000000)⟩],
    .empty⟩

theorem checked2495 : row2495.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1182889/2000000), (128597/78125), (14794621/10000000)⟩],
    .empty⟩

theorem checked2496 : row2496.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2965453/5000000), (16358591/10000000), (7589773/5000000)⟩],
    .empty⟩

theorem checked2497 : row2497.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2949797/5000000), (16200229/10000000), (1937503/1250000)⟩],
    .empty⟩

theorem checked2498 : row2498.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5864911/10000000), (16029281/10000000), (395027/250000)⟩,
     ⟨(116089/312500), (1728727/2000000), (4699419/5000000)⟩],
    .empty⟩

theorem checked2499 : row2499.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1475669/2500000), (7936301/5000000), (8054229/5000000)⟩,
     ⟨(9461/25000), (339227/400000), (9570239/10000000)⟩],
    .empty⟩

theorem checked2500 : row2500.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3000039/5000000), (15677571/10000000), (4092167/2500000)⟩,
     ⟨(76781/200000), (2080889/2500000), (302369/312500)⟩],
    .empty⟩

theorem checked2501 : row2501.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6092287/10000000), (15471003/10000000), (4151963/2500000)⟩,
     ⟨(242029/625000), (2040709/2500000), (4846393/5000000)⟩],
    .empty⟩

theorem checked2502 : row2502.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3089367/5000000), (15253301/10000000), (16825607/10000000)⟩,
     ⟨(780413/2000000), (7998861/10000000), (4847897/5000000)⟩],
    .empty⟩

theorem checked2503 : row2503.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(195591/312500), (15024897/10000000), (17021591/10000000)⟩,
     ⟨(3927713/10000000), (1957999/2500000), (1210559/1250000)⟩],
    .empty⟩

theorem checked2504 : row2504.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2505 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3150721/5000000), (2957251/2000000), (17103479/10000000)⟩,
     ⟨(782609/2000000), (7658201/10000000), (1901993/2000000)⟩],
    .empty⟩

theorem checked2505 : row2505.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed178 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2492, checked2492⟩
  | ⟨1, _⟩ => ⟨row2493, checked2493⟩
  | ⟨2, _⟩ => ⟨row2494, checked2494⟩
  | ⟨3, _⟩ => ⟨row2495, checked2495⟩
  | ⟨4, _⟩ => ⟨row2496, checked2496⟩
  | ⟨5, _⟩ => ⟨row2497, checked2497⟩
  | ⟨6, _⟩ => ⟨row2498, checked2498⟩
  | ⟨7, _⟩ => ⟨row2499, checked2499⟩
  | ⟨8, _⟩ => ⟨row2500, checked2500⟩
  | ⟨9, _⟩ => ⟨row2501, checked2501⟩
  | ⟨10, _⟩ => ⟨row2502, checked2502⟩
  | ⟨11, _⟩ => ⟨row2503, checked2503⟩
  | ⟨12, _⟩ => ⟨row2504, checked2504⟩
  | ⟨13, _⟩ => ⟨row2505, checked2505⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
