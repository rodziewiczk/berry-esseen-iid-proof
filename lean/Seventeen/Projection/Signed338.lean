module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4509977/5000000), (2574021/1250000), (17470619/10000000)⟩],
    .empty⟩

theorem checked4732 : row4732.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1820297/2000000), (20484269/10000000), (8996071/5000000)⟩],
    .empty⟩

theorem checked4733 : row4733.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(452179/500000), (4007189/2000000), (1845547/1000000)⟩],
    .empty⟩

theorem checked4734 : row4734.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(359071/400000), (9787387/5000000), (4714559/2500000)⟩],
    .empty⟩

theorem checked4735 : row4735.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1774021/2000000), (9541463/5000000), (19173683/10000000)⟩],
    .empty⟩

theorem checked4736 : row4736.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9158701/10000000), (18816289/10000000), (19674777/10000000)⟩],
    .empty⟩

theorem checked4737 : row4737.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9459173/10000000), (3728637/2000000), (4052869/2000000)⟩],
    .empty⟩

theorem checked4738 : row4738.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9742853/10000000), (2304507/1250000), (20802561/10000000)⟩],
    .empty⟩

theorem checked4739 : row4739.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2002071/2000000), (18198821/10000000), (4258127/2000000)⟩],
    .empty⟩

theorem checked4740 : row4740.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10225497/10000000), (17906371/10000000), (21703187/10000000)⟩,
     ⟨(1601529/2500000), (9908921/10000000), (406959/312500)⟩],
    .empty⟩

theorem checked4741 : row4741.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2604729/2500000), (8792837/5000000), (2757929/1250000)⟩,
     ⟨(1609013/2500000), (2411221/2500000), (3240339/2500000)⟩],
    .empty⟩

theorem checked4742 : row4742.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2125211/2000000), (1079239/625000), (11198459/5000000)⟩,
     ⟨(645243/1000000), (9375039/10000000), (12868417/10000000)⟩],
    .empty⟩

theorem checked4743 : row4743.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2146511/2000000), (16864901/10000000), (5655839/2500000)⟩,
     ⟨(6440821/10000000), (9087231/10000000), (317703/250000)⟩],
    .empty⟩

theorem checked4744 : row4744.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5410213/5000000), (8233947/5000000), (355689/156250)⟩,
     ⟨(3179309/5000000), (8792221/10000000), (6180277/5000000)⟩],
    .empty⟩

theorem checked4745 : row4745.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed338 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4732, checked4732⟩
  | ⟨1, _⟩ => ⟨row4733, checked4733⟩
  | ⟨2, _⟩ => ⟨row4734, checked4734⟩
  | ⟨3, _⟩ => ⟨row4735, checked4735⟩
  | ⟨4, _⟩ => ⟨row4736, checked4736⟩
  | ⟨5, _⟩ => ⟨row4737, checked4737⟩
  | ⟨6, _⟩ => ⟨row4738, checked4738⟩
  | ⟨7, _⟩ => ⟨row4739, checked4739⟩
  | ⟨8, _⟩ => ⟨row4740, checked4740⟩
  | ⟨9, _⟩ => ⟨row4741, checked4741⟩
  | ⟨10, _⟩ => ⟨row4742, checked4742⟩
  | ⟨11, _⟩ => ⟨row4743, checked4743⟩
  | ⟨12, _⟩ => ⟨row4744, checked4744⟩
  | ⟨13, _⟩ => ⟨row4745, checked4745⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
