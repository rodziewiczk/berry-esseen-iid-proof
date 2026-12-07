module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12359659/5000000), (698909/400000), (11004339/2500000)⟩,
     ⟨(17040953/10000000), (3594697/2500000), (910393/312500)⟩],
    .empty⟩

theorem checked4032 : row4032.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12329733/5000000), (3488171/2000000), (5475413/1250000)⟩,
     ⟨(17038927/10000000), (14341563/10000000), (29023097/10000000)⟩],
    .empty⟩

theorem checked4033 : row4033.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24561117/10000000), (17346359/10000000), (21784011/5000000)⟩,
     ⟨(17032121/10000000), (2854253/2000000), (225777/78125)⟩],
    .empty⟩

theorem checked4034 : row4034.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12230767/5000000), (17217637/10000000), (43332119/10000000)⟩,
     ⟨(1702453/1000000), (1417391/1000000), (3596973/1250000)⟩],
    .empty⟩

theorem checked4035 : row4035.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24397041/10000000), (17113929/10000000), (1077891/250000)⟩,
     ⟨(8509343/5000000), (7034669/5000000), (28664837/10000000)⟩],
    .empty⟩

theorem checked4036 : row4036.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24291597/10000000), (16983511/10000000), (343013/80000)⟩,
     ⟨(17004479/10000000), (436291/312500), (28532761/10000000)⟩],
    .empty⟩

theorem checked4037 : row4037.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12112063/5000000), (8439971/5000000), (2666163/625000)⟩,
     ⟨(4242291/2500000), (3462849/2500000), (28378291/10000000)⟩],
    .empty⟩

theorem checked4038 : row4038.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2411921/1000000), (3350427/2000000), (2651251/625000)⟩,
     ⟨(4232153/2500000), (3434699/2500000), (705233/250000)⟩],
    .empty⟩

theorem checked4039 : row4039.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24010289/10000000), (4155689/2500000), (42179287/10000000)⟩,
     ⟨(4221277/2500000), (6812853/5000000), (28037537/10000000)⟩],
    .empty⟩

theorem checked4040 : row4040.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5984633/2500000), (3303899/2000000), (5244887/1250000)⟩,
     ⟨(4211579/2500000), (6758803/5000000), (27880261/10000000)⟩],
    .empty⟩

theorem checked4041 : row4041.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4766003/2000000), (2049073/1250000), (10429683/2500000)⟩,
     ⟨(16802257/10000000), (6703499/5000000), (5541737/2000000)⟩],
    .empty⟩

theorem checked4042 : row4042.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4719121/2000000), (8133033/5000000), (41293623/10000000)⟩,
     ⟨(16667219/10000000), (6639637/5000000), (27323333/10000000)⟩],
    .empty⟩

theorem checked4043 : row4043.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4676359/2000000), (16163189/10000000), (40866459/10000000)⟩],
    .empty⟩

theorem checked4044 : row4044.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23120201/10000000), (16030283/10000000), (40410151/10000000)⟩],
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

end Sharp.Step15.Projection
