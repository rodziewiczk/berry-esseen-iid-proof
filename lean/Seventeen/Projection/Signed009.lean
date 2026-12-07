module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(733297/2500000), (1537731/1250000), (6404971/5000000)⟩],
    .empty⟩

theorem checked126 : row126.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1468017/5000000), (1536459/1250000), (6412621/5000000)⟩],
    .empty⟩

theorem checked127 : row127.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1469363/5000000), (6104357/5000000), (3209861/2500000)⟩],
    .empty⟩

theorem checked128 : row128.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2941259/10000000), (6062551/5000000), (3213137/2500000)⟩],
    .empty⟩

theorem checked129 : row129.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(294363/1000000), (12041491/10000000), (6432279/5000000)⟩],
    .empty⟩

theorem checked130 : row130.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(589167/2000000), (2989471/2500000), (6437739/5000000)⟩],
    .empty⟩

theorem checked131 : row131.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2947871/10000000), (5937143/5000000), (3221327/2500000)⟩,
     ⟨(2056129/10000000), (6584231/10000000), (775489/1000000)⟩],
    .empty⟩

theorem checked132 : row132.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row133 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2949733/10000000), (5895351/5000000), (6447027/5000000)⟩,
     ⟨(2056141/10000000), (1634187/2500000), (1554807/2000000)⟩],
    .empty⟩

theorem checked133 : row133.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row134 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2933707/10000000), (2335443/2000000), (12872917/10000000)⟩,
     ⟨(2055629/10000000), (6487527/10000000), (1557707/2000000)⟩],
    .empty⟩

theorem checked134 : row134.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row135 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1467607/5000000), (5796817/5000000), (12879551/10000000)⟩,
     ⟨(82111/400000), (6439967/10000000), (7785633/10000000)⟩],
    .empty⟩

theorem checked135 : row135.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1468269/5000000), (11510079/10000000), (1288511/1000000)⟩,
     ⟨(25623/125000), (6392369/10000000), (1945551/2500000)⟩],
    .empty⟩

theorem checked136 : row136.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2937677/10000000), (2285311/2000000), (12889597/10000000)⟩,
     ⟨(1023411/5000000), (3172369/5000000), (1944561/2500000)⟩],
    .empty⟩

theorem checked137 : row137.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1469247/5000000), (11343067/10000000), (2578459/2000000)⟩,
     ⟨(1021829/5000000), (6297063/10000000), (7773307/10000000)⟩],
    .empty⟩

theorem checked138 : row138.check Seed.band00.val.rho (Seed.band00.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2925017/10000000), (11259619/10000000), (640903/500000)⟩,
     ⟨(2033401/10000000), (780937/1250000), (7717547/10000000)⟩],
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

end Sharp.Seventeen.Projection
