module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(842827/2500000), (622367/500000), (3354847/2500000)⟩],
    .empty⟩

theorem checked112 : row112.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1687191/5000000), (6218773/5000000), (13432549/10000000)⟩,
     ⟨(473957/2000000), (218133/312500), (8000621/10000000)⟩],
    .empty⟩

theorem checked113 : row113.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(211081/625000), (3091449/2500000), (1680589/1250000)⟩,
     ⟨(2373603/10000000), (3474373/5000000), (4023977/5000000)⟩],
    .empty⟩

theorem checked114 : row114.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(211253/625000), (12286699/10000000), (6727939/5000000)⟩,
     ⟨(148597/625000), (6913223/10000000), (8094697/10000000)⟩],
    .empty⟩

theorem checked115 : row115.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1691317/5000000), (2441521/2000000), (13466051/10000000)⟩,
     ⟨(594903/2500000), (137551/200000), (2031651/2500000)⟩],
    .empty⟩

theorem checked116 : row116.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3385051/10000000), (12128517/10000000), (13475233/10000000)⟩,
     ⟨(2379953/10000000), (684173/1000000), (8145719/10000000)⟩],
    .empty⟩

theorem checked117 : row117.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(105853/312500), (12049441/10000000), (3370857/2500000)⟩,
     ⟨(297537/1250000), (1361153/2000000), (8164493/10000000)⟩],
    .empty⟩

theorem checked118 : row118.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(336923/1000000), (5969591/5000000), (3365207/2500000)⟩,
     ⟨(1190079/5000000), (1690113/2500000), (817931/1000000)⟩],
    .empty⟩

theorem checked119 : row119.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1685561/5000000), (1186011/1000000), (13467107/10000000)⟩,
     ⟨(595053/2500000), (1678837/2500000), (8195531/10000000)⟩],
    .empty⟩

theorem checked120 : row120.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(105401/312500), (11781059/10000000), (6736203/5000000)⟩,
     ⟨(2377523/10000000), (3335099/5000000), (8193139/10000000)⟩],
    .empty⟩

theorem checked121 : row121.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1687179/5000000), (5851017/5000000), (1347673/1000000)⟩,
     ⟨(74211/312500), (3312503/5000000), (1638053/2000000)⟩],
    .empty⟩

theorem checked122 : row122.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1687849/5000000), (18161/15625), (6740041/5000000)⟩,
     ⟨(2371897/10000000), (6579777/10000000), (8186907/10000000)⟩],
    .empty⟩

theorem checked123 : row123.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3374861/10000000), (11544079/10000000), (6736369/5000000)⟩,
     ⟨(148001/625000), (326713/500000), (2044247/2500000)⟩],
    .empty⟩

theorem checked124 : row124.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3360791/10000000), (11465157/10000000), (13400633/10000000)⟩,
     ⟨(2354567/10000000), (6485313/10000000), (8110753/10000000)⟩],
    .empty⟩

theorem checked125 : row125.check Seed.band00.val.rho (Seed.band00.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed008 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row112, checked112⟩
  | ⟨1, _⟩ => ⟨row113, checked113⟩
  | ⟨2, _⟩ => ⟨row114, checked114⟩
  | ⟨3, _⟩ => ⟨row115, checked115⟩
  | ⟨4, _⟩ => ⟨row116, checked116⟩
  | ⟨5, _⟩ => ⟨row117, checked117⟩
  | ⟨6, _⟩ => ⟨row118, checked118⟩
  | ⟨7, _⟩ => ⟨row119, checked119⟩
  | ⟨8, _⟩ => ⟨row120, checked120⟩
  | ⟨9, _⟩ => ⟨row121, checked121⟩
  | ⟨10, _⟩ => ⟨row122, checked122⟩
  | ⟨11, _⟩ => ⟨row123, checked123⟩
  | ⟨12, _⟩ => ⟨row124, checked124⟩
  | ⟨13, _⟩ => ⟨row125, checked125⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
