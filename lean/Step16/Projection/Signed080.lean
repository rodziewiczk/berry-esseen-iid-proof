module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(140671/400000), (3513191/2500000), (2918647/2500000)⟩],
    .empty⟩

theorem checked1120 : row1120.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3522749/10000000), (14052503/10000000), (5882813/5000000)⟩],
    .empty⟩

theorem checked1121 : row1121.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3472191/10000000), (6911313/5000000), (11848147/10000000)⟩],
    .empty⟩

theorem checked1122 : row1122.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(684273/2000000), (849477/625000), (11922129/10000000)⟩],
    .empty⟩

theorem checked1123 : row1123.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(842583/2500000), (6679803/5000000), (11987567/10000000)⟩],
    .empty⟩

theorem checked1124 : row1124.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3350303/10000000), (13169949/10000000), (3022383/2500000)⟩],
    .empty⟩

theorem checked1125 : row1125.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3312891/10000000), (2591951/2000000), (6077891/5000000)⟩],
    .empty⟩

theorem checked1126 : row1126.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(329679/1000000), (6420829/5000000), (3076877/2500000)⟩],
    .empty⟩

theorem checked1127 : row1127.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(820129/2500000), (12725157/10000000), (12457099/10000000)⟩],
    .empty⟩

theorem checked1128 : row1128.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3265823/10000000), (12604731/10000000), (12598893/10000000)⟩,
     ⟨(15569/80000), (628051/1000000), (7107741/10000000)⟩],
    .empty⟩

theorem checked1129 : row1129.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(654801/2000000), (12436601/10000000), (793081/625000)⟩,
     ⟨(1965101/10000000), (6189503/10000000), (3569767/5000000)⟩],
    .empty⟩

theorem checked1130 : row1130.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(25874/78125), (12308513/10000000), (6407723/5000000)⟩,
     ⟨(1984031/10000000), (6100767/10000000), (3586103/5000000)⟩],
    .empty⟩

theorem checked1131 : row1131.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1674093/5000000), (1522103/1250000), (12933493/10000000)⟩,
     ⟨(2002213/10000000), (3005703/5000000), (7200443/10000000)⟩],
    .empty⟩

theorem checked1132 : row1132.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1133 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1668167/5000000), (12041657/10000000), (12839713/10000000)⟩],
    .empty⟩

theorem checked1133 : row1133.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed080 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1120, checked1120⟩
  | ⟨1, _⟩ => ⟨row1121, checked1121⟩
  | ⟨2, _⟩ => ⟨row1122, checked1122⟩
  | ⟨3, _⟩ => ⟨row1123, checked1123⟩
  | ⟨4, _⟩ => ⟨row1124, checked1124⟩
  | ⟨5, _⟩ => ⟨row1125, checked1125⟩
  | ⟨6, _⟩ => ⟨row1126, checked1126⟩
  | ⟨7, _⟩ => ⟨row1127, checked1127⟩
  | ⟨8, _⟩ => ⟨row1128, checked1128⟩
  | ⟨9, _⟩ => ⟨row1129, checked1129⟩
  | ⟨10, _⟩ => ⟨row1130, checked1130⟩
  | ⟨11, _⟩ => ⟨row1131, checked1131⟩
  | ⟨12, _⟩ => ⟨row1132, checked1132⟩
  | ⟨13, _⟩ => ⟨row1133, checked1133⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
