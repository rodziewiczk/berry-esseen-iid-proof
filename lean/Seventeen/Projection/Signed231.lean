module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2991997/2500000), (3770177/2000000), (29540837/10000000)⟩],
    .empty⟩

theorem checked3234 : row3234.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row3235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2400747/2000000), (3691653/2000000), (5873551/2000000)⟩],
    .empty⟩

theorem checked3235 : row3235.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row3236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5998363/5000000), (3604813/2000000), (14572977/5000000)⟩],
    .empty⟩

theorem checked3236 : row3236.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row3237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(149693/125000), (17589203/10000000), (5779881/2000000)⟩],
    .empty⟩

theorem checked3237 : row3237.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row3238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11938317/10000000), (8576253/5000000), (28627899/10000000)⟩],
    .empty⟩

theorem checked3238 : row3238.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row3239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11888927/10000000), (1671761/1000000), (28335139/10000000)⟩],
    .empty⟩

theorem checked3239 : row3239.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row3240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2956077/2500000), (4070473/2500000), (3502457/1250000)⟩],
    .empty⟩

theorem checked3240 : row3240.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row3241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11747821/10000000), (15852281/10000000), (17303/6250)⟩],
    .empty⟩

theorem checked3241 : row3241.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row3242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5829149/5000000), (3087203/2000000), (546607/200000)⟩],
    .empty⟩

theorem checked3242 : row3242.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row3243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11554769/10000000), (15019827/10000000), (1347809/500000)⟩],
    .empty⟩

theorem checked3243 : row3243.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row3244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1425559/1250000), (14574189/10000000), (26537899/10000000)⟩],
    .empty⟩

theorem checked3244 : row3244.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row3245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11280661/10000000), (3541297/2500000), (1633239/625000)⟩],
    .empty⟩

theorem checked3245 : row3245.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row3246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2775877/2500000), (857627/625000), (25675719/10000000)⟩],
    .empty⟩

theorem checked3246 : row3246.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row3247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10667707/10000000), (6641831/5000000), (6167691/2500000)⟩],
    .empty⟩

theorem checked3247 : row3247.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed231 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3234, checked3234⟩
  | ⟨1, _⟩ => ⟨row3235, checked3235⟩
  | ⟨2, _⟩ => ⟨row3236, checked3236⟩
  | ⟨3, _⟩ => ⟨row3237, checked3237⟩
  | ⟨4, _⟩ => ⟨row3238, checked3238⟩
  | ⟨5, _⟩ => ⟨row3239, checked3239⟩
  | ⟨6, _⟩ => ⟨row3240, checked3240⟩
  | ⟨7, _⟩ => ⟨row3241, checked3241⟩
  | ⟨8, _⟩ => ⟨row3242, checked3242⟩
  | ⟨9, _⟩ => ⟨row3243, checked3243⟩
  | ⟨10, _⟩ => ⟨row3244, checked3244⟩
  | ⟨11, _⟩ => ⟨row3245, checked3245⟩
  | ⟨12, _⟩ => ⟨row3246, checked3246⟩
  | ⟨13, _⟩ => ⟨row3247, checked3247⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
