module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1428 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8505403/10000000), (7860931/5000000), (11436363/5000000)⟩],
    .empty⟩

theorem checked1428 : row1428.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1429 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8519303/10000000), (15573071/10000000), (22825897/10000000)⟩],
    .empty⟩

theorem checked1429 : row1429.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1430 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8529933/10000000), (7677139/5000000), (5692741/2500000)⟩],
    .empty⟩

theorem checked1430 : row1430.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1431 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8537273/10000000), (7567867/5000000), (177407/78125)⟩],
    .empty⟩

theorem checked1431 : row1431.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1432 : ProjectionRecord :=
  ⟨.defect,
    [⟨(85143/100000), (7444559/5000000), (11306509/5000000)⟩],
    .empty⟩

theorem checked1432 : row1432.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1433 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4257513/5000000), (7335653/5000000), (4506977/2000000)⟩],
    .empty⟩

theorem checked1433 : row1433.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1434 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8472629/10000000), (7206053/5000000), (11206747/5000000)⟩],
    .empty⟩

theorem checked1434 : row1434.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1435 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8466741/10000000), (141953/100000), (2790097/1250000)⟩],
    .empty⟩

theorem checked1435 : row1435.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(263471/312500), (2790247/2000000), (11098611/5000000)⟩],
    .empty⟩

theorem checked1436 : row1436.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4209311/5000000), (13739879/10000000), (4418099/2000000)⟩],
    .empty⟩

theorem checked1437 : row1437.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8364899/10000000), (13495157/10000000), (21943061/10000000)⟩,
     ⟨(5824059/10000000), (8808503/10000000), (2650707/2000000)⟩],
    .empty⟩

theorem checked1438 : row1438.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8345983/10000000), (13289389/10000000), (2727871/1250000)⟩,
     ⟨(5807571/10000000), (8673801/10000000), (659291/500000)⟩],
    .empty⟩

theorem checked1439 : row1439.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(82979/100000), (6529041/5000000), (21673279/10000000)⟩,
     ⟨(5787751/10000000), (2134123/2500000), (13106669/10000000)⟩],
    .empty⟩

theorem checked1440 : row1440.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1441 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2045197/2500000), (1285369/1000000), (5325609/2500000)⟩],
    .empty⟩

theorem checked1441 : row1441.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed102 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1428, checked1428⟩
  | ⟨1, _⟩ => ⟨row1429, checked1429⟩
  | ⟨2, _⟩ => ⟨row1430, checked1430⟩
  | ⟨3, _⟩ => ⟨row1431, checked1431⟩
  | ⟨4, _⟩ => ⟨row1432, checked1432⟩
  | ⟨5, _⟩ => ⟨row1433, checked1433⟩
  | ⟨6, _⟩ => ⟨row1434, checked1434⟩
  | ⟨7, _⟩ => ⟨row1435, checked1435⟩
  | ⟨8, _⟩ => ⟨row1436, checked1436⟩
  | ⟨9, _⟩ => ⟨row1437, checked1437⟩
  | ⟨10, _⟩ => ⟨row1438, checked1438⟩
  | ⟨11, _⟩ => ⟨row1439, checked1439⟩
  | ⟨12, _⟩ => ⟨row1440, checked1440⟩
  | ⟨13, _⟩ => ⟨row1441, checked1441⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
