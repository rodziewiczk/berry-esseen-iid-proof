module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(401771/500000), (8724197/5000000), (22000893/10000000)⟩],
    .empty⟩

theorem checked2380 : row2380.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4043689/5000000), (17134993/10000000), (11003321/5000000)⟩],
    .empty⟩

theorem checked2381 : row2381.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8130503/10000000), (26811/16000), (10993771/5000000)⟩],
    .empty⟩

theorem checked2382 : row2382.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4082263/5000000), (16377807/10000000), (10972187/5000000)⟩],
    .empty⟩

theorem checked2383 : row2383.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8162693/10000000), (15970801/10000000), (4370787/2000000)⟩],
    .empty⟩

theorem checked2384 : row2384.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8177967/10000000), (15590853/10000000), (10882577/5000000)⟩],
    .empty⟩

theorem checked2385 : row2385.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(63591/78125), (947847/625000), (2161531/1000000)⟩],
    .empty⟩

theorem checked2386 : row2386.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(162717/200000), (7393021/5000000), (21484013/10000000)⟩],
    .empty⟩

theorem checked2387 : row2387.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(323859/400000), (3595087/2500000), (21309427/10000000)⟩],
    .empty⟩

theorem checked2388 : row2388.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4023951/5000000), (3496269/2500000), (10557851/5000000)⟩],
    .empty⟩

theorem checked2389 : row2389.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(39869/50000), (3395189/2500000), (20889053/10000000)⟩],
    .empty⟩

theorem checked2390 : row2390.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7907237/10000000), (6597147/5000000), (20659089/10000000)⟩],
    .empty⟩

theorem checked2391 : row2391.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7816829/10000000), (12794479/10000000), (20398687/10000000)⟩],
    .empty⟩

theorem checked2392 : row2392.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7620909/10000000), (3102987/2500000), (4963669/2500000)⟩],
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

end Sharp.Step16.Projection
