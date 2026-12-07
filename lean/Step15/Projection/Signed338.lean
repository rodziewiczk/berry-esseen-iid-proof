module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(216573/200000), (21142383/10000000), (179533/100000)⟩],
    .empty⟩

theorem checked4732 : row4732.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10922937/10000000), (5251037/2500000), (18466667/10000000)⟩],
    .empty⟩

theorem checked4733 : row4733.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10860611/10000000), (10270781/5000000), (9459907/5000000)⟩],
    .empty⟩

theorem checked4734 : row4734.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1347901/1250000), (10032047/5000000), (3861773/2000000)⟩],
    .empty⟩

theorem checked4735 : row4735.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(426581/400000), (4890141/2500000), (9807101/5000000)⟩],
    .empty⟩

theorem checked4736 : row4736.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10975387/10000000), (9643321/5000000), (20108329/10000000)⟩],
    .empty⟩

theorem checked4737 : row4737.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2263249/2000000), (1193893/625000), (10343/5000)⟩,
     ⟨(7003159/10000000), (10981647/10000000), (12644471/10000000)⟩],
    .empty⟩

theorem checked4738 : row4738.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11598469/10000000), (2357327/1250000), (21187983/10000000)⟩,
     ⟨(3622527/5000000), (2687277/2500000), (13080281/10000000)⟩],
    .empty⟩

theorem checked4739 : row4739.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11905269/10000000), (4653643/2500000), (4333629/2000000)⟩,
     ⟨(1865579/2500000), (4203/4000), (13431413/10000000)⟩],
    .empty⟩

theorem checked4740 : row4740.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12146403/10000000), (18312789/10000000), (22070097/10000000)⟩,
     ⟨(1904651/2500000), (10248619/10000000), (13637121/10000000)⟩],
    .empty⟩

theorem checked4741 : row4741.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6206691/5000000), (18017873/10000000), (1122573/500000)⟩,
     ⟨(7682933/10000000), (49923/50000), (13632107/10000000)⟩],
    .empty⟩

theorem checked4742 : row4742.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(393829/312500), (17662679/10000000), (22748813/10000000)⟩,
     ⟨(7720149/10000000), (2425887/2500000), (6785533/5000000)⟩],
    .empty⟩

theorem checked4743 : row4743.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(638131/500000), (17282773/10000000), (4598571/2000000)⟩,
     ⟨(965477/1250000), (9413391/10000000), (13439569/10000000)⟩],
    .empty⟩

theorem checked4744 : row4744.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4745 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1601669/1250000), (16844829/10000000), (11552083/5000000)⟩,
     ⟨(1880927/2500000), (9097653/10000000), (3220183/2500000)⟩],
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

end Sharp.Step15.Projection
