module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(637427/2500000), (6068363/5000000), (282277/250000)⟩],
    .empty⟩

theorem checked168 : row168.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(254557/1000000), (12112597/10000000), (2828579/2500000)⟩],
    .empty⟩

theorem checked169 : row169.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2529697/10000000), (12020239/10000000), (5668139/5000000)⟩],
    .empty⟩

theorem checked170 : row170.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2513851/10000000), (11927821/10000000), (5678483/5000000)⟩,
     ⟨(812411/5000000), (3122009/5000000), (6707739/10000000)⟩],
    .empty⟩

theorem checked171 : row171.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1249017/5000000), (11835349/10000000), (11376381/10000000)⟩,
     ⟨(1626633/10000000), (3100027/5000000), (1688173/2500000)⟩],
    .empty⟩

theorem checked172 : row172.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2482251/10000000), (2935707/2500000), (455781/400000)⟩,
     ⟨(1625879/10000000), (1538989/2500000), (423307/625000)⟩],
    .empty⟩

theorem checked173 : row173.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(308313/1250000), (11650263/10000000), (5705699/5000000)⟩,
     ⟨(812481/5000000), (3052209/5000000), (53056/78125)⟩],
    .empty⟩

theorem checked174 : row174.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2450797/10000000), (5778831/5000000), (11427003/10000000)⟩,
     ⟨(1624053/10000000), (3024539/5000000), (1702261/2500000)⟩],
    .empty⟩

theorem checked175 : row175.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1221459/5000000), (1146503/1000000), (11441341/10000000)⟩,
     ⟨(405821/2500000), (5994381/10000000), (273109/400000)⟩],
    .empty⟩

theorem checked176 : row176.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2444493/10000000), (11372373/10000000), (5727207/5000000)⟩,
     ⟨(405109/2500000), (5941063/10000000), (3414611/5000000)⟩],
    .empty⟩

theorem checked177 : row177.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(38217/156250), (11279697/10000000), (458649/400000)⟩,
     ⟨(808541/5000000), (2943937/5000000), (170667/250000)⟩],
    .empty⟩

theorem checked178 : row178.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24471/100000), (174797/156250), (11476777/10000000)⟩,
     ⟨(806821/5000000), (2917319/5000000), (1364703/2000000)⟩],
    .empty⟩

theorem checked179 : row179.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3917/16000), (11094313/10000000), (11486073/10000000)⟩,
     ⟨(322023/2000000), (5781363/10000000), (3409863/5000000)⟩],
    .empty⟩

theorem checked180 : row180.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2420553/10000000), (5485029/5000000), (11399851/10000000)⟩,
     ⟨(400013/2500000), (1431293/2500000), (6762631/10000000)⟩],
    .empty⟩

theorem checked181 : row181.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed012 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row168, checked168⟩
  | ⟨1, _⟩ => ⟨row169, checked169⟩
  | ⟨2, _⟩ => ⟨row170, checked170⟩
  | ⟨3, _⟩ => ⟨row171, checked171⟩
  | ⟨4, _⟩ => ⟨row172, checked172⟩
  | ⟨5, _⟩ => ⟨row173, checked173⟩
  | ⟨6, _⟩ => ⟨row174, checked174⟩
  | ⟨7, _⟩ => ⟨row175, checked175⟩
  | ⟨8, _⟩ => ⟨row176, checked176⟩
  | ⟨9, _⟩ => ⟨row177, checked177⟩
  | ⟨10, _⟩ => ⟨row178, checked178⟩
  | ⟨11, _⟩ => ⟨row179, checked179⟩
  | ⟨12, _⟩ => ⟨row180, checked180⟩
  | ⟨13, _⟩ => ⟨row181, checked181⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
