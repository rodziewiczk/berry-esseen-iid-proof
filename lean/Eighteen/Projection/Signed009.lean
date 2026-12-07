module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(340017/1250000), (381601/312500), (12720487/10000000)⟩],
    .empty⟩

theorem checked126 : row126.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2722827/10000000), (6100599/5000000), (12735993/10000000)⟩],
    .empty⟩

theorem checked127 : row127.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1362687/5000000), (6059109/5000000), (6375199/5000000)⟩],
    .empty⟩

theorem checked128 : row128.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(272777/1000000), (1504323/1250000), (1595463/1250000)⟩],
    .empty⟩

theorem checked129 : row129.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1365007/5000000), (11950949/10000000), (12775913/10000000)⟩],
    .empty⟩

theorem checked130 : row130.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1366051/5000000), (11867319/10000000), (3196757/2500000)⟩],
    .empty⟩

theorem checked131 : row131.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2734029/10000000), (5891849/5000000), (3199263/2500000)⟩],
    .empty⟩

theorem checked132 : row132.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row133 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1367897/5000000), (11700091/10000000), (1280599/1000000)⟩],
    .empty⟩

theorem checked133 : row133.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2721627/10000000), (11588023/10000000), (799153/625000)⟩],
    .empty⟩

theorem checked134 : row134.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(170191/625000), (575221/500000), (12793267/10000000)⟩],
    .empty⟩

theorem checked135 : row135.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2724313/10000000), (5710421/5000000), (12799007/10000000)⟩,
     ⟨(1907923/10000000), (63333/100000), (240801/312500)⟩],
    .empty⟩

theorem checked136 : row136.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(545079/2000000), (708581/625000), (1600459/1250000)⟩,
     ⟨(952517/5000000), (1257173/2000000), (3850751/5000000)⟩],
    .empty⟩

theorem checked137 : row137.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1363087/5000000), (5626893/5000000), (2561309/2000000)⟩,
     ⟨(190201/1000000), (6238391/10000000), (1924101/2500000)⟩],
    .empty⟩

theorem checked138 : row138.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2713483/10000000), (11170317/10000000), (6366149/5000000)⟩,
     ⟨(378587/2000000), (1547317/2500000), (955553/1250000)⟩],
    .empty⟩

theorem checked139 : row139.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed009 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row126, checked126⟩
  | ⟨1, _⟩ => ⟨row127, checked127⟩
  | ⟨2, _⟩ => ⟨row128, checked128⟩
  | ⟨3, _⟩ => ⟨row129, checked129⟩
  | ⟨4, _⟩ => ⟨row130, checked130⟩
  | ⟨5, _⟩ => ⟨row131, checked131⟩
  | ⟨6, _⟩ => ⟨row132, checked132⟩
  | ⟨7, _⟩ => ⟨row133, checked133⟩
  | ⟨8, _⟩ => ⟨row134, checked134⟩
  | ⟨9, _⟩ => ⟨row135, checked135⟩
  | ⟨10, _⟩ => ⟨row136, checked136⟩
  | ⟨11, _⟩ => ⟨row137, checked137⟩
  | ⟨12, _⟩ => ⟨row138, checked138⟩
  | ⟨13, _⟩ => ⟨row139, checked139⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
