module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1487187/2000000), (692443/400000), (437499/200000)⟩],
    .empty⟩

theorem checked2380 : row2380.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3742353/5000000), (16998249/10000000), (10941039/5000000)⟩],
    .empty⟩

theorem checked2381 : row2381.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1881293/2500000), (16620557/10000000), (546607/250000)⟩],
    .empty⟩

theorem checked2382 : row2382.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(188927/250000), (1624191/1000000), (10911169/5000000)⟩],
    .empty⟩

theorem checked2383 : row2383.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3778477/5000000), (7918457/5000000), (21734499/10000000)⟩],
    .empty⟩

theorem checked2384 : row2384.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1892811/2500000), (772869/500000), (10823393/5000000)⟩],
    .empty⟩

theorem checked2385 : row2385.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3768729/5000000), (15034613/10000000), (2149987/1000000)⟩],
    .empty⟩

theorem checked2386 : row2386.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(941729/1250000), (7327761/5000000), (10684747/5000000)⟩],
    .empty⟩

theorem checked2387 : row2387.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3749203/5000000), (14251811/10000000), (10598577/5000000)⟩],
    .empty⟩

theorem checked2388 : row2388.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1863581/2500000), (6931693/5000000), (10502793/5000000)⟩],
    .empty⟩

theorem checked2389 : row2389.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7386923/10000000), (841349/625000), (20781561/10000000)⟩],
    .empty⟩

theorem checked2390 : row2390.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45787/62500), (2615411/2000000), (2055359/1000000)⟩],
    .empty⟩

theorem checked2391 : row2391.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3621607/5000000), (1584977/1250000), (10147847/5000000)⟩],
    .empty⟩

theorem checked2392 : row2392.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7060697/10000000), (384351/312500), (9876419/5000000)⟩],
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

end Sharp.Seventeen.Projection
