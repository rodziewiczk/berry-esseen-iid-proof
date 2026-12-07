module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6923363/10000000), (537379/312500), (21769611/10000000)⟩],
    .empty⟩

theorem checked2380 : row2380.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6969317/10000000), (8441893/5000000), (21777901/10000000)⟩],
    .empty⟩

theorem checked2381 : row2381.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(875929/1250000), (4126613/2500000), (21761199/10000000)⟩],
    .empty⟩

theorem checked2382 : row2382.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(281499/400000), (16128159/10000000), (2172029/1000000)⟩],
    .empty⟩

theorem checked2383 : row2383.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7038631/10000000), (15724891/10000000), (21634669/10000000)⟩],
    .empty⟩

theorem checked2384 : row2384.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1410411/2000000), (3836427/2500000), (21547859/10000000)⟩],
    .empty⟩

theorem checked2385 : row2385.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7022003/10000000), (3731293/2500000), (5350871/2500000)⟩],
    .empty⟩

theorem checked2386 : row2386.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3509269/5000000), (14546439/10000000), (664809/312500)⟩],
    .empty⟩

theorem checked2387 : row2387.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6986379/10000000), (2829459/2000000), (10551733/5000000)⟩],
    .empty⟩

theorem checked2388 : row2388.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6946049/10000000), (550473/400000), (10456871/5000000)⟩],
    .empty⟩

theorem checked2389 : row2389.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1376861/2000000), (3340561/2500000), (10346003/5000000)⟩],
    .empty⟩

theorem checked2390 : row2390.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1707/2500), (12979379/10000000), (20465739/10000000)⟩],
    .empty⟩

theorem checked2391 : row2391.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1687959/2500000), (12584411/10000000), (10105017/5000000)⟩],
    .empty⟩

theorem checked2392 : row2392.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3290481/5000000), (190711/156250), (19668181/10000000)⟩],
    .empty⟩

theorem checked2393 : row2393.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed170 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2380, checked2380⟩
  | ⟨1, _⟩ => ⟨row2381, checked2381⟩
  | ⟨2, _⟩ => ⟨row2382, checked2382⟩
  | ⟨3, _⟩ => ⟨row2383, checked2383⟩
  | ⟨4, _⟩ => ⟨row2384, checked2384⟩
  | ⟨5, _⟩ => ⟨row2385, checked2385⟩
  | ⟨6, _⟩ => ⟨row2386, checked2386⟩
  | ⟨7, _⟩ => ⟨row2387, checked2387⟩
  | ⟨8, _⟩ => ⟨row2388, checked2388⟩
  | ⟨9, _⟩ => ⟨row2389, checked2389⟩
  | ⟨10, _⟩ => ⟨row2390, checked2390⟩
  | ⟨11, _⟩ => ⟨row2391, checked2391⟩
  | ⟨12, _⟩ => ⟨row2392, checked2392⟩
  | ⟨13, _⟩ => ⟨row2393, checked2393⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
