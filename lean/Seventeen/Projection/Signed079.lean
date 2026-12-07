module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1106 : ProjectionRecord :=
  ⟨.defect,
    [⟨(809411/2500000), (13919411/10000000), (6094667/5000000)⟩],
    .empty⟩

theorem checked1106 : row1106.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1107 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3216323/10000000), (2760009/2000000), (2454891/2000000)⟩],
    .empty⟩

theorem checked1107 : row1107.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1108 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1585291/5000000), (13571049/10000000), (12350461/10000000)⟩],
    .empty⟩

theorem checked1108 : row1108.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1109 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1562297/5000000), (1667609/1250000), (12417359/10000000)⟩],
    .empty⟩

theorem checked1109 : row1109.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1110 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1539209/5000000), (6554803/5000000), (12475173/10000000)⟩],
    .empty⟩

theorem checked1110 : row1110.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1111 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3032117/10000000), (2575469/2000000), (12523941/10000000)⟩],
    .empty⟩

theorem checked1111 : row1111.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1112 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2985753/10000000), (12644183/10000000), (12563713/10000000)⟩],
    .empty⟩

theorem checked1112 : row1112.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1113 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2979501/10000000), (310267/250000), (6297277/5000000)⟩],
    .empty⟩

theorem checked1113 : row1113.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1114 : ProjectionRecord :=
  ⟨.defect,
    [⟨(600349/2000000), (6105863/5000000), (6323237/5000000)⟩],
    .empty⟩

theorem checked1114 : row1114.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1115 : ProjectionRecord :=
  ⟨.defect,
    [⟨(607901/2000000), (6046581/5000000), (6390817/5000000)⟩],
    .empty⟩

theorem checked1115 : row1115.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1537889/5000000), (5985389/5000000), (6454221/5000000)⟩],
    .empty⟩

theorem checked1116 : row1116.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1555237/5000000), (1184469/1000000), (2605363/2000000)⟩],
    .empty⟩

theorem checked1117 : row1117.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1118 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1558159/5000000), (5836391/5000000), (6548297/5000000)⟩],
    .empty⟩

theorem checked1118 : row1118.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1119 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(312421/1000000), (11539529/10000000), (13093179/10000000)⟩],
    .empty⟩

theorem checked1119 : row1119.check Seed.band02.val.rho (Seed.band02.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed079 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1106, checked1106⟩
  | ⟨1, _⟩ => ⟨row1107, checked1107⟩
  | ⟨2, _⟩ => ⟨row1108, checked1108⟩
  | ⟨3, _⟩ => ⟨row1109, checked1109⟩
  | ⟨4, _⟩ => ⟨row1110, checked1110⟩
  | ⟨5, _⟩ => ⟨row1111, checked1111⟩
  | ⟨6, _⟩ => ⟨row1112, checked1112⟩
  | ⟨7, _⟩ => ⟨row1113, checked1113⟩
  | ⟨8, _⟩ => ⟨row1114, checked1114⟩
  | ⟨9, _⟩ => ⟨row1115, checked1115⟩
  | ⟨10, _⟩ => ⟨row1116, checked1116⟩
  | ⟨11, _⟩ => ⟨row1117, checked1117⟩
  | ⟨12, _⟩ => ⟨row1118, checked1118⟩
  | ⟨13, _⟩ => ⟨row1119, checked1119⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
