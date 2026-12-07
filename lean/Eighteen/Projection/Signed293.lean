module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7946113/5000000), (9950837/5000000), (7300927/2000000)⟩],
    .empty⟩

theorem checked4102 : row4102.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15842111/10000000), (19453687/10000000), (36095107/10000000)⟩],
    .empty⟩

theorem checked4103 : row4103.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4104 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15777383/10000000), (9503679/5000000), (35666421/10000000)⟩],
    .empty⟩

theorem checked4104 : row4104.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4105 : ProjectionRecord :=
  ⟨.defect,
    [⟨(245217/156250), (18558991/10000000), (8804107/2500000)⟩],
    .empty⟩

theorem checked4105 : row4105.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3113913/2000000), (4522221/2500000), (8682587/2500000)⟩],
    .empty⟩

theorem checked4106 : row4106.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3863687/2500000), (4410553/2500000), (8561089/2500000)⟩],
    .empty⟩

theorem checked4107 : row4107.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15298847/10000000), (1073903/625000), (33723443/10000000)⟩],
    .empty⟩

theorem checked4108 : row4108.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1515663/1000000), (16755971/10000000), (3320647/1000000)⟩],
    .empty⟩

theorem checked4109 : row4109.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7486713/5000000), (16307933/10000000), (8163919/2500000)⟩],
    .empty⟩

theorem checked4110 : row4110.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(738891/500000), (7931321/5000000), (6418281/2000000)⟩],
    .empty⟩

theorem checked4111 : row4111.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3642931/2500000), (15421529/10000000), (31515297/10000000)⟩],
    .empty⟩

theorem checked4112 : row4112.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3588307/2500000), (14982771/10000000), (30926291/10000000)⟩],
    .empty⟩

theorem checked4113 : row4113.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14018859/10000000), (7273959/5000000), (1205013/400000)⟩],
    .empty⟩

theorem checked4114 : row4114.check Seed.band09.val.rho (Seed.band09.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2689233/2000000), (441167/312500), (28861397/10000000)⟩],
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

end Sharp.Eighteen.Projection
