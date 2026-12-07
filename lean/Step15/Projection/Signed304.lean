module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8800389/10000000), (1973421/1000000), (4643813/2500000)⟩],
    .empty⟩

theorem checked4256 : row4256.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8798301/10000000), (779029/400000), (18972159/10000000)⟩],
    .empty⟩

theorem checked4257 : row4257.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(68719/78125), (19023327/10000000), (120893/62500)⟩],
    .empty⟩

theorem checked4258 : row4258.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2251939/2500000), (18525773/10000000), (1961919/1000000)⟩],
    .empty⟩

theorem checked4259 : row4259.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9162623/10000000), (17987501/10000000), (4951879/2500000)⟩],
    .empty⟩

theorem checked4260 : row4260.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9343411/10000000), (1747627/1000000), (9986793/5000000)⟩],
    .empty⟩

theorem checked4261 : row4261.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9499381/10000000), (530113/312500), (1255187/625000)⟩],
    .empty⟩

theorem checked4262 : row4262.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4852287/5000000), (830259/500000), (4068391/2000000)⟩],
    .empty⟩

theorem checked4263 : row4263.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9916583/10000000), (816847/500000), (2589039/1250000)⟩],
    .empty⟩

theorem checked4264 : row4264.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10106589/10000000), (16043197/10000000), (5258509/2500000)⟩,
     ⟨(1112439/2000000), (8613247/10000000), (11869713/10000000)⟩],
    .empty⟩

theorem checked4265 : row4265.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10272761/10000000), (15725179/10000000), (4261279/2000000)⟩,
     ⟨(5599173/10000000), (208893/250000), (11830847/10000000)⟩],
    .empty⟩

theorem checked4266 : row4266.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296597/1250000), (1535203/1000000), (21501147/10000000)⟩,
     ⟨(2808377/5000000), (8086577/10000000), (5872263/5000000)⟩],
    .empty⟩

theorem checked4267 : row4267.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10487099/10000000), (374741/250000), (10836719/5000000)⟩,
     ⟨(5620783/10000000), (7814403/10000000), (11628327/10000000)⟩],
    .empty⟩

theorem checked4268 : row4268.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4269 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10444531/10000000), (1458487/1000000), (21609071/10000000)⟩],
    .empty⟩

theorem checked4269 : row4269.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed304 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4256, checked4256⟩
  | ⟨1, _⟩ => ⟨row4257, checked4257⟩
  | ⟨2, _⟩ => ⟨row4258, checked4258⟩
  | ⟨3, _⟩ => ⟨row4259, checked4259⟩
  | ⟨4, _⟩ => ⟨row4260, checked4260⟩
  | ⟨5, _⟩ => ⟨row4261, checked4261⟩
  | ⟨6, _⟩ => ⟨row4262, checked4262⟩
  | ⟨7, _⟩ => ⟨row4263, checked4263⟩
  | ⟨8, _⟩ => ⟨row4264, checked4264⟩
  | ⟨9, _⟩ => ⟨row4265, checked4265⟩
  | ⟨10, _⟩ => ⟨row4266, checked4266⟩
  | ⟨11, _⟩ => ⟨row4267, checked4267⟩
  | ⟨12, _⟩ => ⟨row4268, checked4268⟩
  | ⟨13, _⟩ => ⟨row4269, checked4269⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
