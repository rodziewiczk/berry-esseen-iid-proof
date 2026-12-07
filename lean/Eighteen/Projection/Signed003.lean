module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row42 : ProjectionRecord :=
  ⟨.defect,
    [⟨(931083/2500000), (12323571/10000000), (15738431/10000000)⟩],
    .empty⟩

theorem checked42 : row42.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row43 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3725759/10000000), (1539429/1250000), (7869583/5000000)⟩],
    .empty⟩

theorem checked43 : row43.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row44 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3727103/10000000), (1230691/1000000), (1573947/1000000)⟩],
    .empty⟩

theorem checked44 : row44.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row45 : ProjectionRecord :=
  ⟨.defect,
    [⟨(932091/2500000), (1228101/1000000), (3147869/2000000)⟩],
    .empty⟩

theorem checked45 : row45.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row46 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1864771/5000000), (6115359/5000000), (1967349/1250000)⟩],
    .empty⟩

theorem checked46 : row46.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row47 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1865317/5000000), (1522557/1250000), (15737813/10000000)⟩],
    .empty⟩

theorem checked47 : row47.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row48 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1865821/5000000), (485209/400000), (1967051/1250000)⟩],
    .empty⟩

theorem checked48 : row48.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row49 : ProjectionRecord :=
  ⟨.defect,
    [⟨(746513/2000000), (12080027/10000000), (15734579/10000000)⟩],
    .empty⟩

theorem checked49 : row49.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row50 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1866701/5000000), (12029863/10000000), (1966541/1250000)⟩],
    .empty⟩

theorem checked50 : row50.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row51 : ProjectionRecord :=
  ⟨.defect,
    [⟨(466769/1250000), (11979733/10000000), (1966207/1250000)⟩],
    .empty⟩

theorem checked51 : row51.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row52 : ProjectionRecord :=
  ⟨.defect,
    [⟨(116713/312500), (5964819/5000000), (3931641/2500000)⟩],
    .empty⟩

theorem checked52 : row52.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row53 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1864549/5000000), (11879579/10000000), (784597/500000)⟩],
    .empty⟩

theorem checked53 : row53.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row54 : ProjectionRecord :=
  ⟨.defect,
    [⟨(929851/2500000), (5915321/5000000), (7818833/5000000)⟩],
    .empty⟩

theorem checked54 : row54.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row55 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3691131/10000000), (734579/625000), (1944341/1250000)⟩],
    .empty⟩

theorem checked55 : row55.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed003 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row42, checked42⟩
  | ⟨1, _⟩ => ⟨row43, checked43⟩
  | ⟨2, _⟩ => ⟨row44, checked44⟩
  | ⟨3, _⟩ => ⟨row45, checked45⟩
  | ⟨4, _⟩ => ⟨row46, checked46⟩
  | ⟨5, _⟩ => ⟨row47, checked47⟩
  | ⟨6, _⟩ => ⟨row48, checked48⟩
  | ⟨7, _⟩ => ⟨row49, checked49⟩
  | ⟨8, _⟩ => ⟨row50, checked50⟩
  | ⟨9, _⟩ => ⟨row51, checked51⟩
  | ⟨10, _⟩ => ⟨row52, checked52⟩
  | ⟨11, _⟩ => ⟨row53, checked53⟩
  | ⟨12, _⟩ => ⟨row54, checked54⟩
  | ⟨13, _⟩ => ⟨row55, checked55⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
