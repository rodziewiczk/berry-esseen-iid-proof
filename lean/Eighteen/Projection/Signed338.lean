module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1046247/1250000), (10234301/5000000), (8669587/5000000)⟩],
    .empty⟩

theorem checked4732 : row4732.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(844307/1000000), (20359503/10000000), (446521/250000)⟩],
    .empty⟩

theorem checked4733 : row4733.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2096053/2500000), (3981727/2000000), (18323877/10000000)⟩],
    .empty⟩

theorem checked4734 : row4734.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2079231/2500000), (19444833/10000000), (9363147/5000000)⟩],
    .empty⟩

theorem checked4735 : row4735.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8214441/10000000), (18952103/10000000), (9521559/5000000)⟩],
    .empty⟩

theorem checked4736 : row4736.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8485741/10000000), (18682293/10000000), (977163/500000)⟩],
    .empty⟩

theorem checked4737 : row4737.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2191611/2500000), (9253343/5000000), (20132569/10000000)⟩],
    .empty⟩

theorem checked4738 : row4738.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9031921/10000000), (18297481/10000000), (20670911/10000000)⟩],
    .empty⟩

theorem checked4739 : row4739.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(185643/200000), (18058127/10000000), (4231803/2000000)⟩],
    .empty⟩

theorem checked4740 : row4740.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(592811/625000), (17764933/10000000), (5393207/2500000)⟩],
    .empty⟩

theorem checked4741 : row4741.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9667343/10000000), (436087/250000), (4386843/2000000)⟩,
     ⟨(1492293/2500000), (1905333/2000000), (99456/78125)⟩],
    .empty⟩

theorem checked4742 : row4742.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(986007/1000000), (3424589/2000000), (11133477/5000000)⟩,
     ⟨(747227/1250000), (2314119/2500000), (6310367/5000000)⟩],
    .empty⟩

theorem checked4743 : row4743.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9963121/10000000), (3344241/2000000), (22496067/10000000)⟩,
     ⟨(9539/16000), (1794011/2000000), (6223309/5000000)⟩],
    .empty⟩

theorem checked4744 : row4744.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(156969/156250), (16323479/10000000), (11318711/5000000)⟩,
     ⟨(2954871/5000000), (8676411/10000000), (2433809/2000000)⟩],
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

end Sharp.Eighteen.Projection
