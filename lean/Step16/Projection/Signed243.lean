module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1980939/2500000), (19152023/10000000), (3718003/2500000)⟩],
    .empty⟩

theorem checked3402 : row3402.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7962201/10000000), (9534461/5000000), (15218117/10000000)⟩],
    .empty⟩

theorem checked3403 : row3403.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7918827/10000000), (187231/100000), (15562773/10000000)⟩],
    .empty⟩

theorem checked3404 : row3404.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7892873/10000000), (3687791/2000000), (15925481/10000000)⟩],
    .empty⟩

theorem checked3405 : row3405.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(158027/200000), (9167459/5000000), (8214397/5000000)⟩],
    .empty⟩

theorem checked3406 : row3406.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1580053/2000000), (9104709/5000000), (845231/500000)⟩],
    .empty⟩

theorem checked3407 : row3407.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(789453/1000000), (3613309/2000000), (8677679/5000000)⟩,
     ⟨(1014327/2000000), (10150643/10000000), (10666373/10000000)⟩],
    .empty⟩

theorem checked3408 : row3408.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1970029/2500000), (17902923/10000000), (17775847/10000000)⟩,
     ⟨(5192517/10000000), (2485819/2500000), (10944223/10000000)⟩],
    .empty⟩

theorem checked3409 : row3409.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1985741/2500000), (1105881/625000), (2267553/1250000)⟩,
     ⟨(529943/1000000), (1949631/2000000), (11166543/10000000)⟩],
    .empty⟩

theorem checked3410 : row3410.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2029699/2500000), (2186763/1250000), (18501467/10000000)⟩,
     ⟨(5405481/10000000), (2390241/2500000), (88893/78125)⟩],
    .empty⟩

theorem checked3411 : row3411.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4126727/5000000), (3449931/2000000), (9402621/5000000)⟩,
     ⟨(272371/500000), (9363929/10000000), (5689959/5000000)⟩],
    .empty⟩

theorem checked3412 : row3412.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3413 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4188943/5000000), (16988253/10000000), (3815529/2000000)⟩,
     ⟨(109637/200000), (9161061/10000000), (11359933/10000000)⟩],
    .empty⟩

theorem checked3413 : row3413.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3414 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8491087/10000000), (8355287/5000000), (1207381/625000)⟩,
     ⟨(344281/625000), (8952939/10000000), (11317553/10000000)⟩],
    .empty⟩

theorem checked3414 : row3414.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3415 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8567337/10000000), (3283471/2000000), (19464937/10000000)⟩,
     ⟨(5441163/10000000), (1091911/1250000), (10976133/10000000)⟩],
    .empty⟩

theorem checked3415 : row3415.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed243 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3402, checked3402⟩
  | ⟨1, _⟩ => ⟨row3403, checked3403⟩
  | ⟨2, _⟩ => ⟨row3404, checked3404⟩
  | ⟨3, _⟩ => ⟨row3405, checked3405⟩
  | ⟨4, _⟩ => ⟨row3406, checked3406⟩
  | ⟨5, _⟩ => ⟨row3407, checked3407⟩
  | ⟨6, _⟩ => ⟨row3408, checked3408⟩
  | ⟨7, _⟩ => ⟨row3409, checked3409⟩
  | ⟨8, _⟩ => ⟨row3410, checked3410⟩
  | ⟨9, _⟩ => ⟨row3411, checked3411⟩
  | ⟨10, _⟩ => ⟨row3412, checked3412⟩
  | ⟨11, _⟩ => ⟨row3413, checked3413⟩
  | ⟨12, _⟩ => ⟨row3414, checked3414⟩
  | ⟨13, _⟩ => ⟨row3415, checked3415⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
