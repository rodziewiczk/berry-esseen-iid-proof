module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5645639/5000000), (21140163/10000000), (429819/156250)⟩],
    .empty⟩

theorem checked4634 : row4634.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5730493/5000000), (20547229/10000000), (13774027/5000000)⟩],
    .empty⟩

theorem checked4635 : row4635.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5801579/5000000), (1246643/625000), (3440547/1250000)⟩],
    .empty⟩

theorem checked4636 : row4636.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1464573/1250000), (19338781/10000000), (27440877/10000000)⟩],
    .empty⟩

theorem checked4637 : row4637.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5885601/5000000), (18700173/10000000), (6819767/2500000)⟩],
    .empty⟩

theorem checked4638 : row4638.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5912553/5000000), (3616767/2000000), (2708623/1000000)⟩],
    .empty⟩

theorem checked4639 : row4639.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2954973/2500000), (1743947/1000000), (26822093/10000000)⟩],
    .empty⟩

theorem checked4640 : row4640.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2356407/2000000), (1679171/1000000), (26509227/10000000)⟩],
    .empty⟩

theorem checked4641 : row4641.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1171797/1000000), (8079933/5000000), (13077347/5000000)⟩],
    .empty⟩

theorem checked4642 : row4642.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5797293/5000000), (3877919/2500000), (643423/250000)⟩],
    .empty⟩

theorem checked4643 : row4643.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1147471/1000000), (14892187/10000000), (1581417/625000)⟩],
    .empty⟩

theorem checked4644 : row4644.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(706163/625000), (14254463/10000000), (6202747/2500000)⟩],
    .empty⟩

theorem checked4645 : row4645.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11179191/10000000), (274467/200000), (3055947/1250000)⟩],
    .empty⟩

theorem checked4646 : row4646.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2175989/2000000), (6652109/5000000), (11952071/5000000)⟩],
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

end Sharp.Eighteen.Projection
