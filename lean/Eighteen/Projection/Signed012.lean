module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2359687/10000000), (6021533/5000000), (5597513/5000000)⟩],
    .empty⟩

theorem checked168 : row168.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1177899/5000000), (751191/625000), (1402313/1250000)⟩],
    .empty⟩

theorem checked169 : row169.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2340841/10000000), (11926619/10000000), (5620353/5000000)⟩],
    .empty⟩

theorem checked170 : row170.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2325909/10000000), (11834119/10000000), (175963/156250)⟩],
    .empty⟩

theorem checked171 : row171.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(462201/2000000), (2348313/2000000), (5640641/5000000)⟩],
    .empty⟩

theorem checked172 : row172.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1148067/5000000), (36403/31250), (11299657/10000000)⟩],
    .empty⟩

theorem checked173 : row173.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2281297/10000000), (11556311/10000000), (5658379/5000000)⟩],
    .empty⟩

theorem checked174 : row174.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1133249/5000000), (91709/80000), (2833147/2500000)⟩,
     ⟨(188539/1250000), (5989259/10000000), (3368039/5000000)⟩],
    .empty⟩

theorem checked175 : row175.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2258443/10000000), (5685453/5000000), (2836787/2500000)⟩,
     ⟨(1507527/10000000), (1483693/2500000), (6754719/10000000)⟩],
    .empty⟩

theorem checked176 : row176.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1129969/5000000), (5639081/5000000), (11360441/10000000)⟩,
     ⟨(1881/12500), (47053/80000), (3378039/5000000)⟩],
    .empty⟩

theorem checked177 : row177.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(452253/2000000), (5592699/5000000), (2843117/2500000)⟩,
     ⟨(1501599/10000000), (5828599/10000000), (3376689/5000000)⟩],
    .empty⟩

theorem checked178 : row178.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2262419/10000000), (11092621/10000000), (177863/156250)⟩,
     ⟨(1498319/10000000), (577553/1000000), (6750059/10000000)⟩],
    .empty⟩

theorem checked179 : row179.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(565849/2500000), (2749959/2500000), (356023/312500)⟩,
     ⟨(373743/2500000), (5722427/10000000), (6746237/10000000)⟩],
    .empty⟩

theorem checked180 : row180.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2238351/10000000), (5438483/5000000), (11307993/10000000)⟩,
     ⟨(1486871/10000000), (1133337/2000000), (1340213/2000000)⟩],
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

end Sharp.Eighteen.Projection
