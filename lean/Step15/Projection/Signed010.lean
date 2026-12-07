module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26363/80000), (1250823/1000000), (12556049/10000000)⟩,
     ⟨(2245397/10000000), (6799573/10000000), (1852801/2500000)⟩],
    .empty⟩

theorem checked140 : row140.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(103077/312500), (780767/625000), (12572593/10000000)⟩,
     ⟨(2248569/10000000), (1699551/2500000), (466333/625000)⟩],
    .empty⟩

theorem checked141 : row141.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(25792/78125), (6202401/5000000), (314699/250000)⟩,
     ⟨(2251919/10000000), (6758889/10000000), (938851/1250000)⟩],
    .empty⟩

theorem checked142 : row142.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(660821/2000000), (3079331/2500000), (1575269/1250000)⟩,
     ⟨(281939/1250000), (6719387/10000000), (7560209/10000000)⟩],
    .empty⟩

theorem checked143 : row143.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(661329/2000000), (3057461/2500000), (3153793/2500000)⟩,
     ⟨(2258611/10000000), (6679701/10000000), (1520869/2000000)⟩],
    .empty⟩

theorem checked144 : row144.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(51703/156250), (6071183/5000000), (6313511/5000000)⟩,
     ⟨(1129311/5000000), (6639837/10000000), (7625603/10000000)⟩],
    .empty⟩

theorem checked145 : row145.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1655571/5000000), (6027447/5000000), (2527541/2000000)⟩,
     ⟨(2258639/10000000), (206129/312500), (7646463/10000000)⟩],
    .empty⟩

theorem checked146 : row146.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(51767/156250), (5983717/5000000), (505889/400000)⟩,
     ⟨(2258659/10000000), (3272913/5000000), (7666919/10000000)⟩],
    .empty⟩

theorem checked147 : row147.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(828707/2500000), (1187999/1000000), (395487/312500)⟩,
     ⟨(2258679/10000000), (3247733/5000000), (960871/1250000)⟩],
    .empty⟩

theorem checked148 : row148.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(829089/2500000), (11792567/10000000), (12662787/10000000)⟩,
     ⟨(140949/625000), (6445053/10000000), (3841731/5000000)⟩],
    .empty⟩

theorem checked149 : row149.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(131779/400000), (11670977/10000000), (3158921/2500000)⟩,
     ⟨(281371/1250000), (6392373/10000000), (7674967/10000000)⟩],
    .empty⟩

theorem checked150 : row150.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(329557/1000000), (2895891/2500000), (12640639/10000000)⟩,
     ⟨(449449/2000000), (3170943/5000000), (7670203/10000000)⟩],
    .empty⟩

theorem checked151 : row151.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3296441/10000000), (11496187/10000000), (12644447/10000000)⟩,
     ⟨(1120651/5000000), (6291353/10000000), (7651067/10000000)⟩],
    .empty⟩

theorem checked152 : row152.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3282353/10000000), (11408849/10000000), (12575859/10000000)⟩,
     ⟨(2225253/10000000), (6236067/10000000), (7577101/10000000)⟩],
    .empty⟩

theorem checked153 : row153.check Seed.band00.val.rho (Seed.band00.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed010 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row140, checked140⟩
  | ⟨1, _⟩ => ⟨row141, checked141⟩
  | ⟨2, _⟩ => ⟨row142, checked142⟩
  | ⟨3, _⟩ => ⟨row143, checked143⟩
  | ⟨4, _⟩ => ⟨row144, checked144⟩
  | ⟨5, _⟩ => ⟨row145, checked145⟩
  | ⟨6, _⟩ => ⟨row146, checked146⟩
  | ⟨7, _⟩ => ⟨row147, checked147⟩
  | ⟨8, _⟩ => ⟨row148, checked148⟩
  | ⟨9, _⟩ => ⟨row149, checked149⟩
  | ⟨10, _⟩ => ⟨row150, checked150⟩
  | ⟨11, _⟩ => ⟨row151, checked151⟩
  | ⟨12, _⟩ => ⟨row152, checked152⟩
  | ⟨13, _⟩ => ⟨row153, checked153⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
