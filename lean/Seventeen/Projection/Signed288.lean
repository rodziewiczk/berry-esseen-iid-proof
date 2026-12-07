module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10708933/5000000), (17200781/10000000), (10947851/2500000)⟩],
    .empty⟩

theorem checked4032 : row4032.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4272873/2000000), (17169569/10000000), (10894397/2500000)⟩],
    .empty⟩

theorem checked4033 : row4033.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21281309/10000000), (8539477/5000000), (5418143/1250000)⟩],
    .empty⟩

theorem checked4034 : row4034.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10598567/5000000), (1695417/1000000), (43112043/10000000)⟩],
    .empty⟩

theorem checked4035 : row4035.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10569789/5000000), (8425653/5000000), (1715831/400000)⟩],
    .empty⟩

theorem checked4036 : row4036.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2631413/1250000), (20907/12500), (42660191/10000000)⟩],
    .empty⟩

theorem checked4037 : row4037.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20991149/10000000), (16622867/10000000), (4244237/1000000)⟩],
    .empty⟩

theorem checked4038 : row4038.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20902237/10000000), (2062363/1250000), (8441299/2000000)⟩],
    .empty⟩

theorem checked4039 : row4039.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20810783/10000000), (3274819/2000000), (1049227/250000)⟩],
    .empty⟩

theorem checked4040 : row4040.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20746887/10000000), (8135829/5000000), (41749063/10000000)⟩],
    .empty⟩

theorem checked4041 : row4041.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20654757/10000000), (16148507/10000000), (41511347/10000000)⟩],
    .empty⟩

theorem checked4042 : row4042.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4090339/2000000), (8012857/5000000), (41088333/10000000)⟩],
    .empty⟩

theorem checked4043 : row4043.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2532839/1250000), (318473/200000), (20330371/5000000)⟩],
    .empty⟩

theorem checked4044 : row4044.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10021763/5000000), (1975041/1250000), (20105679/5000000)⟩],
    .empty⟩

theorem checked4045 : row4045.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed288 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4032, checked4032⟩
  | ⟨1, _⟩ => ⟨row4033, checked4033⟩
  | ⟨2, _⟩ => ⟨row4034, checked4034⟩
  | ⟨3, _⟩ => ⟨row4035, checked4035⟩
  | ⟨4, _⟩ => ⟨row4036, checked4036⟩
  | ⟨5, _⟩ => ⟨row4037, checked4037⟩
  | ⟨6, _⟩ => ⟨row4038, checked4038⟩
  | ⟨7, _⟩ => ⟨row4039, checked4039⟩
  | ⟨8, _⟩ => ⟨row4040, checked4040⟩
  | ⟨9, _⟩ => ⟨row4041, checked4041⟩
  | ⟨10, _⟩ => ⟨row4042, checked4042⟩
  | ⟨11, _⟩ => ⟨row4043, checked4043⟩
  | ⟨12, _⟩ => ⟨row4044, checked4044⟩
  | ⟨13, _⟩ => ⟨row4045, checked4045⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
