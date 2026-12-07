module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1377249/2000000), (13617993/10000000), (20570761/10000000)⟩],
    .empty⟩

theorem checked476 : row476.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6888131/10000000), (1700449/1250000), (20554957/10000000)⟩],
    .empty⟩

theorem checked477 : row477.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6889713/10000000), (13588397/10000000), (20538257/10000000)⟩],
    .empty⟩

theorem checked478 : row478.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(689099/1000000), (13516953/10000000), (5130167/2500000)⟩],
    .empty⟩

theorem checked479 : row479.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6891961/10000000), (13445329/10000000), (10251097/5000000)⟩],
    .empty⟩

theorem checked480 : row480.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3446313/5000000), (3343447/2500000), (20482843/10000000)⟩,
     ⟨(5051339/10000000), (547339/625000), (6256763/5000000)⟩],
    .empty⟩

theorem checked481 : row481.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(861623/1250000), (13302333/10000000), (1023131/500000)⟩,
     ⟨(2527319/5000000), (8722153/10000000), (12527719/10000000)⟩],
    .empty⟩

theorem checked482 : row482.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(343093/500000), (1319377/1000000), (20409087/10000000)⟩,
     ⟨(39494/78125), (4339179/5000000), (6266203/5000000)⟩],
    .empty⟩

theorem checked483 : row483.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3430801/5000000), (6561257/5000000), (20387181/10000000)⟩,
     ⟨(5055111/10000000), (345427/400000), (6265743/5000000)⟩],
    .empty⟩

theorem checked484 : row484.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6861037/10000000), (1631419/1250000), (20364421/10000000)⟩,
     ⟨(1010481/2000000), (26853/31250), (12519367/10000000)⟩],
    .empty⟩

theorem checked485 : row485.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1715041/2500000), (1622549/1250000), (20340811/10000000)⟩,
     ⟨(315597/625000), (8550217/10000000), (12506709/10000000)⟩],
    .empty⟩

theorem checked486 : row486.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6853459/10000000), (322811/250000), (10149439/5000000)⟩,
     ⟨(5043633/10000000), (4253317/5000000), (12480949/10000000)⟩],
    .empty⟩

theorem checked487 : row487.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6826229/10000000), (2568913/2000000), (10096019/5000000)⟩,
     ⟨(251267/500000), (8458483/10000000), (496281/400000)⟩],
    .empty⟩

theorem checked488 : row488.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1699693/2500000), (12776769/10000000), (5021117/2500000)⟩,
     ⟨(2502527/5000000), (8408399/10000000), (6165343/5000000)⟩],
    .empty⟩

theorem checked489 : row489.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed034 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row476, checked476⟩
  | ⟨1, _⟩ => ⟨row477, checked477⟩
  | ⟨2, _⟩ => ⟨row478, checked478⟩
  | ⟨3, _⟩ => ⟨row479, checked479⟩
  | ⟨4, _⟩ => ⟨row480, checked480⟩
  | ⟨5, _⟩ => ⟨row481, checked481⟩
  | ⟨6, _⟩ => ⟨row482, checked482⟩
  | ⟨7, _⟩ => ⟨row483, checked483⟩
  | ⟨8, _⟩ => ⟨row484, checked484⟩
  | ⟨9, _⟩ => ⟨row485, checked485⟩
  | ⟨10, _⟩ => ⟨row486, checked486⟩
  | ⟨11, _⟩ => ⟨row487, checked487⟩
  | ⟨12, _⟩ => ⟨row488, checked488⟩
  | ⟨13, _⟩ => ⟨row489, checked489⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
