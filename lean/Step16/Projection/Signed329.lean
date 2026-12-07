module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15506399/10000000), (21691821/10000000), (6310207/2000000)⟩],
    .empty⟩

theorem checked4606 : row4606.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3119019/2000000), (21074689/10000000), (6272229/2000000)⟩],
    .empty⟩

theorem checked4607 : row4607.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3922259/2500000), (10241289/5000000), (31145611/10000000)⟩],
    .empty⟩

theorem checked4608 : row4608.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3926559/2500000), (19853763/10000000), (30854881/10000000)⟩],
    .empty⟩

theorem checked4609 : row4609.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15695777/10000000), (961353/500000), (30523399/10000000)⟩],
    .empty⟩

theorem checked4610 : row4610.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15652683/10000000), (1162467/625000), (30150443/10000000)⟩],
    .empty⟩

theorem checked4611 : row4611.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7767893/5000000), (17940551/10000000), (297129/100000)⟩],
    .empty⟩

theorem checked4612 : row4612.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7712621/5000000), (865569/500000), (14631053/5000000)⟩],
    .empty⟩

theorem checked4613 : row4613.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15252899/10000000), (16672579/10000000), (28757877/10000000)⟩],
    .empty⟩

theorem checked4614 : row4614.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15048307/10000000), (16043911/10000000), (14109877/5000000)⟩],
    .empty⟩

theorem checked4615 : row4615.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14817229/10000000), (15419717/10000000), (27652409/10000000)⟩],
    .empty⟩

theorem checked4616 : row4616.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14561133/10000000), (14801029/10000000), (5411543/2000000)⟩,
     ⟨(72449/78125), (4865527/5000000), (127368/78125)⟩],
    .empty⟩

theorem checked4617 : row4617.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4618 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(114253/80000), (1773611/1250000), (1057499/400000)⟩],
    .empty⟩

theorem checked4618 : row4618.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4619 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2717923/2000000), (13560551/10000000), (5034751/2000000)⟩],
    .empty⟩

theorem checked4619 : row4619.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed329 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4606, checked4606⟩
  | ⟨1, _⟩ => ⟨row4607, checked4607⟩
  | ⟨2, _⟩ => ⟨row4608, checked4608⟩
  | ⟨3, _⟩ => ⟨row4609, checked4609⟩
  | ⟨4, _⟩ => ⟨row4610, checked4610⟩
  | ⟨5, _⟩ => ⟨row4611, checked4611⟩
  | ⟨6, _⟩ => ⟨row4612, checked4612⟩
  | ⟨7, _⟩ => ⟨row4613, checked4613⟩
  | ⟨8, _⟩ => ⟨row4614, checked4614⟩
  | ⟨9, _⟩ => ⟨row4615, checked4615⟩
  | ⟨10, _⟩ => ⟨row4616, checked4616⟩
  | ⟨11, _⟩ => ⟨row4617, checked4617⟩
  | ⟨12, _⟩ => ⟨row4618, checked4618⟩
  | ⟨13, _⟩ => ⟨row4619, checked4619⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
