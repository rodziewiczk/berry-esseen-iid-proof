module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(240601/312500), (1242689/625000), (16615489/10000000)⟩],
    .empty⟩

theorem checked4284 : row4284.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row4285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3880109/5000000), (3955127/2000000), (17080611/10000000)⟩],
    .empty⟩

theorem checked4285 : row4285.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row4286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3838337/5000000), (9662173/5000000), (8735131/5000000)⟩],
    .empty⟩

theorem checked4286 : row4286.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row4287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3806309/5000000), (18885749/10000000), (17832307/10000000)⟩],
    .empty⟩

theorem checked4287 : row4287.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row4288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7525307/10000000), (4607317/2500000), (4531009/2500000)⟩],
    .empty⟩

theorem checked4288 : row4288.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row4289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1900623/2500000), (3636587/2000000), (1859279/1000000)⟩],
    .empty⟩

theorem checked4289 : row4289.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row4290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7840789/10000000), (1801211/1000000), (1195439/625000)⟩],
    .empty⟩

theorem checked4290 : row4290.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row4291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2016761/2500000), (2226541/1250000), (1961661/1000000)⟩],
    .empty⟩

theorem checked4291 : row4291.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row4292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1650671/2000000), (17561711/10000000), (20038827/10000000)⟩],
    .empty⟩

theorem checked4292 : row4292.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row4293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8455259/10000000), (8656161/5000000), (5110239/2500000)⟩],
    .empty⟩

theorem checked4293 : row4293.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row4294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8610679/10000000), (8505761/5000000), (519297/250000)⟩,
     ⟨(266489/500000), (2302071/2500000), (5973923/5000000)⟩],
    .empty⟩

theorem checked4294 : row4294.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row4295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(349927/400000), (834359/500000), (4211191/2000000)⟩,
     ⟨(5342237/10000000), (4477519/5000000), (11854879/10000000)⟩],
    .empty⟩

theorem checked4295 : row4295.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row4296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8866439/10000000), (16340521/10000000), (1330783/625000)⟩,
     ⟨(1335189/2500000), (8694157/10000000), (2930811/2500000)⟩],
    .empty⟩

theorem checked4296 : row4296.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row4297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1116693/1250000), (159729/100000), (10705157/5000000)⟩,
     ⟨(331957/625000), (4211807/5000000), (1150257/1000000)⟩],
    .empty⟩

theorem checked4297 : row4297.check Seed.band09.val.rho (Seed.band09.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed306 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4284, checked4284⟩
  | ⟨1, _⟩ => ⟨row4285, checked4285⟩
  | ⟨2, _⟩ => ⟨row4286, checked4286⟩
  | ⟨3, _⟩ => ⟨row4287, checked4287⟩
  | ⟨4, _⟩ => ⟨row4288, checked4288⟩
  | ⟨5, _⟩ => ⟨row4289, checked4289⟩
  | ⟨6, _⟩ => ⟨row4290, checked4290⟩
  | ⟨7, _⟩ => ⟨row4291, checked4291⟩
  | ⟨8, _⟩ => ⟨row4292, checked4292⟩
  | ⟨9, _⟩ => ⟨row4293, checked4293⟩
  | ⟨10, _⟩ => ⟨row4294, checked4294⟩
  | ⟨11, _⟩ => ⟨row4295, checked4295⟩
  | ⟨12, _⟩ => ⟨row4296, checked4296⟩
  | ⟨13, _⟩ => ⟨row4297, checked4297⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
