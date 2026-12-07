module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2776381/10000000), (98007/80000), (5704059/5000000)⟩,
     ⟨(1757053/10000000), (3206971/5000000), (416263/625000)⟩],
    .empty⟩

theorem checked168 : row168.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2771961/10000000), (3056651/2500000), (11431063/10000000)⟩,
     ⟨(14069/80000), (3203751/5000000), (3353843/5000000)⟩],
    .empty⟩

theorem checked169 : row169.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2755053/10000000), (6067173/5000000), (11452737/10000000)⟩,
     ⟨(13752/78125), (159087/250000), (1350571/2000000)⟩],
    .empty⟩

theorem checked170 : row170.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(684543/2500000), (3010507/2500000), (11473141/10000000)⟩,
     ⟨(220267/1250000), (1579829/2500000), (339911/500000)⟩],
    .empty⟩

theorem checked171 : row171.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2721323/10000000), (11949657/10000000), (2873069/2500000)⟩,
     ⟨(220521/1250000), (1568753/2500000), (3421489/5000000)⟩],
    .empty⟩

theorem checked172 : row172.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2704509/10000000), (11857239/10000000), (11510143/10000000)⟩,
     ⟨(176343/1000000), (3115287/5000000), (6863051/10000000)⟩],
    .empty⟩

theorem checked173 : row173.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2687733/10000000), (11764779/10000000), (11526743/10000000)⟩,
     ⟨(1762513/10000000), (6178639/10000000), (3440579/5000000)⟩],
    .empty⟩

theorem checked174 : row174.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2670999/10000000), (2918071/2500000), (11542079/10000000)⟩,
     ⟨(880801/5000000), (765369/1250000), (21559/31250)⟩],
    .empty⟩

theorem checked175 : row175.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2663413/10000000), (5789879/5000000), (11556151/10000000)⟩,
     ⟨(880433/5000000), (6068021/10000000), (864703/1250000)⟩],
    .empty⟩

theorem checked176 : row176.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1332537/5000000), (11487209/10000000), (11568963/10000000)⟩,
     ⟨(219737/1250000), (6014509/10000000), (6919291/10000000)⟩],
    .empty⟩

theorem checked177 : row177.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1333273/5000000), (5697321/5000000), (5790259/5000000)⟩,
     ⟨(87719/500000), (1192227/2000000), (432309/625000)⟩],
    .empty⟩

theorem checked178 : row178.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1333911/5000000), (11302063/10000000), (11590817/10000000)⟩,
     ⟨(1750771/10000000), (1476927/2500000), (6913971/10000000)⟩],
    .empty⟩

theorem checked179 : row179.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2668899/10000000), (11209479/10000000), (1449983/1250000)⟩,
     ⟨(1747001/10000000), (5854237/10000000), (6909869/10000000)⟩],
    .empty⟩

theorem checked180 : row180.check Seed.band00.val.rho (Seed.band00.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1319123/5000000), (1108359/1000000), (11511891/10000000)⟩,
     ⟨(1733921/10000000), (2898349/5000000), (6838001/10000000)⟩],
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

end Sharp.Step16.Projection
