module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1766337/2500000), (3598479/2000000), (4399863/2500000)⟩],
    .empty⟩

theorem checked3346 : row3346.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(715387/1000000), (18048333/10000000), (17881109/10000000)⟩],
    .empty⟩

theorem checked3347 : row3347.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7203121/10000000), (17610867/10000000), (566283/312500)⟩],
    .empty⟩

theorem checked3348 : row3348.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7307397/10000000), (17132787/10000000), (2285473/1250000)⟩],
    .empty⟩

theorem checked3349 : row3349.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1858959/2500000), (16681731/10000000), (576117/312500)⟩],
    .empty⟩

theorem checked3350 : row3350.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7515081/10000000), (809701/500000), (1157253/625000)⟩],
    .empty⟩

theorem checked3351 : row3351.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7580009/10000000), (196283/125000), (18557103/10000000)⟩],
    .empty⟩

theorem checked3352 : row3352.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(953733/1250000), (15214037/10000000), (4640093/2500000)⟩],
    .empty⟩

theorem checked3353 : row3353.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3873893/5000000), (14865533/10000000), (18693631/10000000)⟩],
    .empty⟩

theorem checked3354 : row3354.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(156873/200000), (7288117/5000000), (18916311/10000000)⟩],
    .empty⟩

theorem checked3355 : row3355.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7960609/10000000), (7151333/5000000), (30611/16000)⟩,
     ⟨(4343353/10000000), (3769853/5000000), (10458507/10000000)⟩],
    .empty⟩

theorem checked3356 : row3356.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4011643/5000000), (3494927/2500000), (19280163/10000000)⟩,
     ⟨(1091863/2500000), (7317293/10000000), (5206351/5000000)⟩],
    .empty⟩

theorem checked3357 : row3357.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3358 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8108171/10000000), (6843117/5000000), (19422381/10000000)⟩],
    .empty⟩

theorem checked3358 : row3358.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3359 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1584093/2000000), (13347829/10000000), (9505639/5000000)⟩],
    .empty⟩

theorem checked3359 : row3359.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed239 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3346, checked3346⟩
  | ⟨1, _⟩ => ⟨row3347, checked3347⟩
  | ⟨2, _⟩ => ⟨row3348, checked3348⟩
  | ⟨3, _⟩ => ⟨row3349, checked3349⟩
  | ⟨4, _⟩ => ⟨row3350, checked3350⟩
  | ⟨5, _⟩ => ⟨row3351, checked3351⟩
  | ⟨6, _⟩ => ⟨row3352, checked3352⟩
  | ⟨7, _⟩ => ⟨row3353, checked3353⟩
  | ⟨8, _⟩ => ⟨row3354, checked3354⟩
  | ⟨9, _⟩ => ⟨row3355, checked3355⟩
  | ⟨10, _⟩ => ⟨row3356, checked3356⟩
  | ⟨11, _⟩ => ⟨row3357, checked3357⟩
  | ⟨12, _⟩ => ⟨row3358, checked3358⟩
  | ⟨13, _⟩ => ⟨row3359, checked3359⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
