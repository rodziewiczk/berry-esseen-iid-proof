module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9139309/5000000), (10102937/5000000), (3675063/1000000)⟩],
    .empty⟩

theorem checked4102 : row4102.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18217857/10000000), (9875671/5000000), (36335747/10000000)⟩],
    .empty⟩

theorem checked4103 : row4103.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18141973/10000000), (1929959/1000000), (2243921/625000)⟩],
    .empty⟩

theorem checked4104 : row4104.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18043663/10000000), (188449/100000), (35447821/10000000)⟩],
    .empty⟩

theorem checked4105 : row4105.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17896267/10000000), (18366457/10000000), (17477623/5000000)⟩],
    .empty⟩

theorem checked4106 : row4106.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8881361/5000000), (17913677/10000000), (34464743/10000000)⟩],
    .empty⟩

theorem checked4107 : row4107.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(109867/62500), (17436209/10000000), (33937079/10000000)⟩],
    .empty⟩

theorem checked4108 : row4108.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8707717/5000000), (3400861/2000000), (267333/80000)⟩],
    .empty⟩

theorem checked4109 : row4109.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2150099/1250000), (2068489/1250000), (1026859/312500)⟩],
    .empty⟩

theorem checked4110 : row4110.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1060769/625000), (16094431/10000000), (2018069/625000)⟩],
    .empty⟩

theorem checked4111 : row4111.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2091627/1250000), (15645937/10000000), (31707643/10000000)⟩],
    .empty⟩

theorem checked4112 : row4112.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8239447/5000000), (7599621/5000000), (6222579/2000000)⟩],
    .empty⟩

theorem checked4113 : row4113.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8047071/5000000), (922287/625000), (30306997/10000000)⟩],
    .empty⟩

theorem checked4114 : row4114.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(385989/250000), (7158833/5000000), (907471/312500)⟩],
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

end Sharp.Step16.Projection
