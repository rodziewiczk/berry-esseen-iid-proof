module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23837/78125), (12390999/10000000), (1155173/1000000)⟩,
     ⟨(384433/2000000), (6509111/10000000), (3386011/5000000)⟩],
    .empty⟩

theorem checked168 : row168.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3046393/10000000), (6183279/5000000), (2893581/2500000)⟩,
     ⟨(15393/80000), (6502577/10000000), (3410209/5000000)⟩],
    .empty⟩

theorem checked169 : row169.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(605661/2000000), (613721/500000), (2898913/2500000)⟩,
     ⟨(60191/312500), (1614539/2500000), (686617/1000000)⟩],
    .empty⟩

theorem checked170 : row170.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1505123/5000000), (761389/625000), (5807857/5000000)⟩,
     ⟨(1928267/10000000), (801699/1250000), (6911309/10000000)⟩],
    .empty⟩

theorem checked171 : row171.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(149611/500000), (12089977/10000000), (11634511/10000000)⟩,
     ⟨(965289/5000000), (6368891/10000000), (1738957/2500000)⟩],
    .empty⟩

theorem checked172 : row172.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(297423/1000000), (2399537/2000000), (2330409/2000000)⟩,
     ⟨(15439/80000), (790507/1250000), (697573/1000000)⟩],
    .empty⟩

theorem checked173 : row173.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2956281/10000000), (1488169/1250000), (11668317/10000000)⟩,
     ⟨(964487/5000000), (1567897/2500000), (54638/78125)⟩],
    .empty⟩

theorem checked174 : row174.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(367297/1250000), (2362597/2000000), (91276/78125)⟩,
     ⟨(77123/400000), (3107749/5000000), (3505603/5000000)⟩],
    .empty⟩

theorem checked175 : row175.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2931243/10000000), (11720589/10000000), (5848541/5000000)⟩,
     ⟨(385481/2000000), (1232061/2000000), (219689/312500)⟩],
    .empty⟩

theorem checked176 : row176.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2933003/10000000), (11628171/10000000), (585479/500000)⟩,
     ⟨(384863/2000000), (610657/1000000), (703193/1000000)⟩],
    .empty⟩

theorem checked177 : row177.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2934559/10000000), (11535737/10000000), (468833/400000)⟩,
     ⟨(1920633/10000000), (6052983/10000000), (7029829/10000000)⟩],
    .empty⟩

theorem checked178 : row178.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1467953/5000000), (2860823/2500000), (586541/500000)⟩,
     ⟨(119803/625000), (2999669/5000000), (7027097/10000000)⟩],
    .empty⟩

theorem checked179 : row179.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(36713/125000), (5675421/5000000), (733723/625000)⟩,
     ⟨(955243/5000000), (2972821/5000000), (1751567/2500000)⟩],
    .empty⟩

theorem checked180 : row180.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row181 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(181411/625000), (5611513/5000000), (5824763/5000000)⟩,
     ⟨(236949/1250000), (1471579/2500000), (1386547/2000000)⟩],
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

end Sharp.Step15.Projection
