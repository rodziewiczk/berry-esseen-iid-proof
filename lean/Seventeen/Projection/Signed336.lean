module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8055917/10000000), (20004389/10000000), (3814383/2000000)⟩],
    .empty⟩

theorem checked4704 : row4704.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8058147/10000000), (9868617/5000000), (19511847/10000000)⟩],
    .empty⟩

theorem checked4705 : row4705.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4083649/5000000), (19249329/10000000), (9952579/5000000)⟩],
    .empty⟩

theorem checked4706 : row4706.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(523957/625000), (4680963/2500000), (808179/400000)⟩],
    .empty⟩

theorem checked4707 : row4707.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2144361/2500000), (18183877/10000000), (255419/125000)⟩],
    .empty⟩

theorem checked4708 : row4708.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4376997/5000000), (4409299/2500000), (20600509/10000000)⟩],
    .empty⟩

theorem checked4709 : row4709.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4435229/5000000), (8529667/5000000), (10338439/5000000)⟩],
    .empty⟩

theorem checked4710 : row4710.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2267291/2500000), (8335537/5000000), (167481/80000)⟩],
    .empty⟩

theorem checked4711 : row4711.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2319239/2500000), (3277071/2000000), (333203/156250)⟩],
    .empty⟩

theorem checked4712 : row4712.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9460341/10000000), (16070257/10000000), (21658491/10000000)⟩],
    .empty⟩

theorem checked4713 : row4713.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9617389/10000000), (629091/400000), (21934821/10000000)⟩],
    .empty⟩

theorem checked4714 : row4714.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(971017/1000000), (3832779/2500000), (22126609/10000000)⟩,
     ⟨(2620189/5000000), (63167/78125), (1474531/1250000)⟩],
    .empty⟩

theorem checked4715 : row4715.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4716 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(76643/78125), (14950259/10000000), (22287201/10000000)⟩],
    .empty⟩

theorem checked4716 : row4716.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4717 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(488373/500000), (14520027/10000000), (2775777/1250000)⟩],
    .empty⟩

theorem checked4717 : row4717.check Seed.band10.val.rho (Seed.band10.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed336 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4704, checked4704⟩
  | ⟨1, _⟩ => ⟨row4705, checked4705⟩
  | ⟨2, _⟩ => ⟨row4706, checked4706⟩
  | ⟨3, _⟩ => ⟨row4707, checked4707⟩
  | ⟨4, _⟩ => ⟨row4708, checked4708⟩
  | ⟨5, _⟩ => ⟨row4709, checked4709⟩
  | ⟨6, _⟩ => ⟨row4710, checked4710⟩
  | ⟨7, _⟩ => ⟨row4711, checked4711⟩
  | ⟨8, _⟩ => ⟨row4712, checked4712⟩
  | ⟨9, _⟩ => ⟨row4713, checked4713⟩
  | ⟨10, _⟩ => ⟨row4714, checked4714⟩
  | ⟨11, _⟩ => ⟨row4715, checked4715⟩
  | ⟨12, _⟩ => ⟨row4716, checked4716⟩
  | ⟨13, _⟩ => ⟨row4717, checked4717⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
