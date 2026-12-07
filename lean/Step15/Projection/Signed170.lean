module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1749159/2000000), (8806839/5000000), (4430531/2000000)⟩],
    .empty⟩

theorem checked2380 : row2380.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8801387/10000000), (3459917/2000000), (22156753/10000000)⟩],
    .empty⟩

theorem checked2381 : row2381.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8847549/10000000), (2115119/1250000), (11068049/5000000)⟩],
    .empty⟩

theorem checked2382 : row2382.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2220997/2500000), (8270689/5000000), (22091467/10000000)⟩],
    .empty⟩

theorem checked2383 : row2383.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8879869/10000000), (8066011/5000000), (21997961/10000000)⟩],
    .empty⟩

theorem checked2384 : row2384.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8896273/10000000), (15751577/10000000), (342311/156250)⟩],
    .empty⟩

theorem checked2385 : row2385.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8852379/10000000), (7661689/5000000), (10877333/5000000)⟩],
    .empty⟩

theorem checked2386 : row2386.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1106049/1250000), (1867921/1250000), (21622271/10000000)⟩],
    .empty⟩

theorem checked2387 : row2387.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8804187/10000000), (14535359/10000000), (268063/125000)⟩],
    .empty⟩

theorem checked2388 : row2388.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4375083/5000000), (7065989/5000000), (2656097/1250000)⟩],
    .empty⟩

theorem checked2389 : row2389.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8668021/10000000), (6862391/5000000), (2627387/1250000)⟩,
     ⟨(5569519/10000000), (4196441/5000000), (12389347/10000000)⟩],
    .empty⟩

theorem checked2390 : row2390.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8594799/10000000), (104188/78125), (20786789/10000000)⟩,
     ⟨(172527/312500), (65247/80000), (6112751/5000000)⟩],
    .empty⟩

theorem checked2391 : row2391.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2392 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8495207/10000000), (12933309/10000000), (41047/20000)⟩],
    .empty⟩

theorem checked2392 : row2392.check Seed.band05.val.rho (Seed.band05.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2393 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(82837/100000), (6274253/5000000), (19978151/10000000)⟩],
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

end Sharp.Step15.Projection
