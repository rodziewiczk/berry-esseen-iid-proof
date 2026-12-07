module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(978281/1000000), (20737969/10000000), (8812783/5000000)⟩],
    .empty⟩

theorem checked4732 : row4732.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9874543/10000000), (1289461/625000), (18146827/10000000)⟩],
    .empty⟩

theorem checked4733 : row4733.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9818517/10000000), (20185939/10000000), (9305213/5000000)⟩],
    .empty⟩

theorem checked4734 : row4734.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1950613/2000000), (19727751/10000000), (2376691/1250000)⟩],
    .empty⟩

theorem checked4735 : row4735.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9642007/10000000), (1923687/1000000), (1932733/1000000)⟩],
    .empty⟩

theorem checked4736 : row4736.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4737 : ProjectionRecord :=
  ⟨.defect,
    [⟨(398017/400000), (9486917/5000000), (9914729/5000000)⟩],
    .empty⟩

theorem checked4737 : row4737.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2568429/2500000), (9401797/5000000), (20419301/10000000)⟩],
    .empty⟩

theorem checked4738 : row4738.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5289153/5000000), (929941/500000), (20957337/10000000)⟩],
    .empty⟩

theorem checked4739 : row4739.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2716417/2500000), (1836399/1000000), (21445341/10000000)⟩,
     ⟨(170429/250000), (5150659/5000000), (2621629/2000000)⟩],
    .empty⟩

theorem checked4740 : row4740.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11094721/10000000), (1807239/1000000), (2185643/1000000)⟩,
     ⟨(1390381/2000000), (628089/625000), (3322209/2500000)⟩],
    .empty⟩

theorem checked4741 : row4741.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5650309/5000000), (17752557/10000000), (5553837/2500000)⟩,
     ⟨(3496333/5000000), (9785611/10000000), (13245521/10000000)⟩],
    .empty⟩

theorem checked4742 : row4742.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11524519/10000000), (1089861/625000), (11274841/5000000)⟩,
     ⟨(1404139/2000000), (1189553/1250000), (6587261/5000000)⟩],
    .empty⟩

theorem checked4743 : row4743.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11634411/10000000), (17033501/10000000), (22773037/10000000)⟩,
     ⟨(1754093/2500000), (9227159/10000000), (1629067/1250000)⟩],
    .empty⟩

theorem checked4744 : row4744.check Seed.band10.val.rho (Seed.band10.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11727891/10000000), (16637319/10000000), (4582613/2000000)⟩,
     ⟨(1377991/2000000), (4465413/5000000), (787053/625000)⟩],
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

end Sharp.Step16.Projection
