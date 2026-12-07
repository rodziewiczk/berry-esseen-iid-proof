module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13126597/10000000), (21472553/10000000), (3475781/1250000)⟩],
    .empty⟩

theorem checked4634 : row4634.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13318711/10000000), (20877399/10000000), (27840289/10000000)⟩],
    .empty⟩

theorem checked4635 : row4635.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3369957/2500000), (506859/250000), (6952869/2500000)⟩],
    .empty⟩

theorem checked4636 : row4636.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3402137/2500000), (393297/200000), (27723273/10000000)⟩],
    .empty⟩

theorem checked4637 : row4637.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6833083/5000000), (19021117/10000000), (13777161/5000000)⟩],
    .empty⟩

theorem checked4638 : row4638.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13727711/10000000), (3680581/2000000), (27357587/10000000)⟩],
    .empty⟩

theorem checked4639 : row4639.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13717797/10000000), (17753553/10000000), (541743/200000)⟩],
    .empty⟩

theorem checked4640 : row4640.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6834763/5000000), (8549873/5000000), (26767457/10000000)⟩],
    .empty⟩

theorem checked4641 : row4641.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13593143/10000000), (8226421/5000000), (26407399/10000000)⟩],
    .empty⟩

theorem checked4642 : row4642.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13443819/10000000), (7897937/5000000), (25980977/10000000)⟩],
    .empty⟩

theorem checked4643 : row4643.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(207881/156250), (758577/500000), (25541907/10000000)⟩,
     ⟨(1611573/2000000), (9450099/10000000), (7564311/5000000)⟩],
    .empty⟩

theorem checked4644 : row4644.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13095691/10000000), (14525099/10000000), (25042373/10000000)⟩,
     ⟨(7919423/10000000), (2258941/2500000), (14733619/10000000)⟩],
    .empty⟩

theorem checked4645 : row4645.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4646 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2590347/2000000), (13985859/10000000), (12336013/5000000)⟩],
    .empty⟩

theorem checked4646 : row4646.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4647 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6302349/5000000), (6780173/5000000), (24125233/10000000)⟩],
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

end Sharp.Step16.Projection
