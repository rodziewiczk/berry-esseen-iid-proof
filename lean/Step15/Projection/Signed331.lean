module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3573829/2500000), (5421253/2500000), (27997149/10000000)⟩],
    .empty⟩

theorem checked4634 : row4634.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7250509/5000000), (21088407/10000000), (2802763/1000000)⟩],
    .empty⟩

theorem checked4635 : row4635.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14673643/10000000), (20483997/10000000), (559911/200000)⟩],
    .empty⟩

theorem checked4636 : row4636.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7405837/5000000), (19873179/10000000), (27904353/10000000)⟩],
    .empty⟩

theorem checked4637 : row4637.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14870539/10000000), (19226249/10000000), (1109237/400000)⟩],
    .empty⟩

theorem checked4638 : row4638.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14936777/10000000), (930341/500000), (27531709/10000000)⟩],
    .empty⟩

theorem checked4639 : row4639.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14923463/10000000), (3590873/2000000), (1703583/625000)⟩],
    .empty⟩

theorem checked4640 : row4640.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3717023/2500000), (8648393/5000000), (6733337/2500000)⟩],
    .empty⟩

theorem checked4641 : row4641.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1478371/1000000), (16644223/10000000), (13284919/5000000)⟩,
     ⟨(1130449/1250000), (5224563/5000000), (16183349/10000000)⟩],
    .empty⟩

theorem checked4642 : row4642.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7308647/5000000), (3994519/2500000), (26138023/10000000)⟩,
     ⟨(111691/125000), (10026203/10000000), (15856021/10000000)⟩],
    .empty⟩

theorem checked4643 : row4643.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14465483/10000000), (3070149/2000000), (25695947/10000000)⟩,
     ⟨(8809753/10000000), (4802703/5000000), (7751371/5000000)⟩],
    .empty⟩

theorem checked4644 : row4644.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7117849/5000000), (14698917/10000000), (12595759/5000000)⟩,
     ⟨(8659473/10000000), (9184173/10000000), (15100103/10000000)⟩],
    .empty⟩

theorem checked4645 : row4645.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(35189/25000), (3538661/2500000), (620421/250000)⟩,
     ⟨(2142793/2500000), (2208029/2500000), (7376239/5000000)⟩],
    .empty⟩

theorem checked4646 : row4646.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4647 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(109587/80000), (1372521/1000000), (12133993/5000000)⟩],
    .empty⟩

theorem checked4647 : row4647.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed331 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4634, checked4634⟩
  | ⟨1, _⟩ => ⟨row4635, checked4635⟩
  | ⟨2, _⟩ => ⟨row4636, checked4636⟩
  | ⟨3, _⟩ => ⟨row4637, checked4637⟩
  | ⟨4, _⟩ => ⟨row4638, checked4638⟩
  | ⟨5, _⟩ => ⟨row4639, checked4639⟩
  | ⟨6, _⟩ => ⟨row4640, checked4640⟩
  | ⟨7, _⟩ => ⟨row4641, checked4641⟩
  | ⟨8, _⟩ => ⟨row4642, checked4642⟩
  | ⟨9, _⟩ => ⟨row4643, checked4643⟩
  | ⟨10, _⟩ => ⟨row4644, checked4644⟩
  | ⟨11, _⟩ => ⟨row4645, checked4645⟩
  | ⟨12, _⟩ => ⟨row4646, checked4646⟩
  | ⟨13, _⟩ => ⟨row4647, checked4647⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
