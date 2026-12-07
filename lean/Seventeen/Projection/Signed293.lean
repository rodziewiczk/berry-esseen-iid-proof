module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16999167/10000000), (501031/250000), (36617377/10000000)⟩],
    .empty⟩

theorem checked4102 : row4102.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16944223/10000000), (19590229/10000000), (18102691/5000000)⟩],
    .empty⟩

theorem checked4103 : row4103.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8437181/5000000), (2392673/1250000), (4471837/1250000)⟩],
    .empty⟩

theorem checked4104 : row4104.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4196019/2500000), (1168131/625000), (8830609/2500000)⟩],
    .empty⟩

theorem checked4105 : row4105.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16649169/10000000), (1138507/625000), (544271/156250)⟩],
    .empty⟩

theorem checked4106 : row4106.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(413143/250000), (17766619/10000000), (1373811/400000)⟩],
    .empty⟩

theorem checked4107 : row4107.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16356927/10000000), (2162303/1250000), (16910621/5000000)⟩],
    .empty⟩

theorem checked4108 : row4108.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8102459/5000000), (2108711/1250000), (33302657/10000000)⟩],
    .empty⟩

theorem checked4109 : row4109.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1000453/625000), (16417781/10000000), (8187233/2500000)⟩],
    .empty⟩

theorem checked4110 : row4110.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15796493/10000000), (7984349/5000000), (8045459/2500000)⟩],
    .empty⟩

theorem checked4111 : row4111.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15575047/10000000), (3104831/2000000), (31603243/10000000)⟩],
    .empty⟩

theorem checked4112 : row4112.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7670053/5000000), (603269/400000), (242278/78125)⟩],
    .empty⟩

theorem checked4113 : row4113.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3745589/2500000), (2928653/2000000), (1888021/625000)⟩],
    .empty⟩

theorem checked4114 : row4114.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(179649/125000), (14209147/10000000), (28942823/10000000)⟩],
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

end Sharp.Seventeen.Projection
