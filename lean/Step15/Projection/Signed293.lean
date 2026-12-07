module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19774309/10000000), (1275093/625000), (9227339/2500000)⟩],
    .empty⟩

theorem checked4102 : row4102.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19706451/10000000), (19942837/10000000), (36491071/10000000)⟩],
    .empty⟩

theorem checked4103 : row4103.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19623411/10000000), (9743851/5000000), (36055337/10000000)⟩],
    .empty⟩

theorem checked4104 : row4104.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9757751/5000000), (1902903/1000000), (17798647/5000000)⟩],
    .empty⟩

theorem checked4105 : row4105.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9676591/5000000), (741817/400000), (35100663/10000000)⟩],
    .empty⟩

theorem checked4106 : row4106.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2400961/1250000), (3617759/2000000), (34607291/10000000)⟩],
    .empty⟩

theorem checked4107 : row4107.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(237569/125000), (2200717/1250000), (34075373/10000000)⟩,
     ⟨(6384177/5000000), (12729983/10000000), (10816307/5000000)⟩],
    .empty⟩

theorem checked4108 : row4108.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1882911/1000000), (8582427/5000000), (16776369/5000000)⟩,
     ⟨(3167811/2500000), (2480461/2000000), (21259073/10000000)⟩],
    .empty⟩

theorem checked4109 : row4109.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2324289/1250000), (16703231/10000000), (6598321/2000000)⟩,
     ⟨(2510857/2000000), (12069671/10000000), (5213397/2500000)⟩],
    .empty⟩

theorem checked4110 : row4110.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18344813/10000000), (8122309/5000000), (16208683/5000000)⟩,
     ⟨(2485449/2000000), (5869507/5000000), (20435603/10000000)⟩],
    .empty⟩

theorem checked4111 : row4111.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(361691/200000), (1973943/1250000), (31832571/10000000)⟩,
     ⟨(3073201/2500000), (11412123/10000000), (10004021/5000000)⟩],
    .empty⟩

theorem checked4112 : row4112.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1112987/625000), (3834967/2500000), (6246841/2000000)⟩,
     ⟨(3036887/2500000), (11086751/10000000), (2445907/1250000)⟩],
    .empty⟩

theorem checked4113 : row4113.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8695757/5000000), (14892321/10000000), (3803151/1250000)⟩,
     ⟨(11934781/10000000), (5373671/5000000), (18981201/10000000)⟩],
    .empty⟩

theorem checked4114 : row4114.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4115 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3336027/2000000), (1444397/1000000), (14575609/5000000)⟩],
    .empty⟩

theorem checked4115 : row4115.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed293 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4102, checked4102⟩
  | ⟨1, _⟩ => ⟨row4103, checked4103⟩
  | ⟨2, _⟩ => ⟨row4104, checked4104⟩
  | ⟨3, _⟩ => ⟨row4105, checked4105⟩
  | ⟨4, _⟩ => ⟨row4106, checked4106⟩
  | ⟨5, _⟩ => ⟨row4107, checked4107⟩
  | ⟨6, _⟩ => ⟨row4108, checked4108⟩
  | ⟨7, _⟩ => ⟨row4109, checked4109⟩
  | ⟨8, _⟩ => ⟨row4110, checked4110⟩
  | ⟨9, _⟩ => ⟨row4111, checked4111⟩
  | ⟨10, _⟩ => ⟨row4112, checked4112⟩
  | ⟨11, _⟩ => ⟨row4113, checked4113⟩
  | ⟨12, _⟩ => ⟨row4114, checked4114⟩
  | ⟨13, _⟩ => ⟨row4115, checked4115⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
