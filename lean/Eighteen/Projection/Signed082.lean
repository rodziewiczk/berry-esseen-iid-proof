module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(696889/2000000), (14738617/10000000), (5559147/5000000)⟩],
    .empty⟩

theorem checked1148 : row1148.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row1149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(866541/2500000), (7316227/5000000), (11214197/10000000)⟩],
    .empty⟩

theorem checked1149 : row1149.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row1150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(428449/1250000), (14425923/10000000), (226241/200000)⟩],
    .empty⟩

theorem checked1150 : row1150.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row1151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3437003/10000000), (3586031/2500000), (359831/312500)⟩],
    .empty⟩

theorem checked1151 : row1151.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row1152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1711671/5000000), (14246911/10000000), (467661/400000)⟩,
     ⟨(205249/1000000), (7565259/10000000), (3511251/5000000)⟩],
    .empty⟩

theorem checked1152 : row1152.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row1153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1704449/5000000), (884091/625000), (593131/500000)⟩,
     ⟨(513379/2500000), (3736791/5000000), (7182687/10000000)⟩],
    .empty⟩

theorem checked1153 : row1153.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row1154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1696863/5000000), (7019917/5000000), (12033187/10000000)⟩,
     ⟨(2054351/10000000), (7380273/10000000), (1827461/2500000)⟩],
    .empty⟩

theorem checked1154 : row1154.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row1155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(675577/2000000), (348253/250000), (12199213/10000000)⟩,
     ⟨(258219/1250000), (7285981/10000000), (3702999/5000000)⟩],
    .empty⟩

theorem checked1155 : row1155.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row1156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1680719/5000000), (2763279/2000000), (6179323/5000000)⟩,
     ⟨(2091027/10000000), (719081/1000000), (7499313/10000000)⟩],
    .empty⟩

theorem checked1156 : row1156.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row1157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1672223/5000000), (13698743/10000000), (2502269/2000000)⟩,
     ⟨(1056027/5000000), (7094861/10000000), (3778851/5000000)⟩],
    .empty⟩

theorem checked1157 : row1157.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row1158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3344479/10000000), (13602987/10000000), (198183/156250)⟩,
     ⟨(532081/2500000), (7000021/10000000), (7580803/10000000)⟩],
    .empty⟩

theorem checked1158 : row1158.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row1159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3326597/10000000), (13477823/10000000), (1602801/1250000)⟩,
     ⟨(428701/2000000), (6902801/10000000), (37981/50000)⟩],
    .empty⟩

theorem checked1159 : row1159.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row1160 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(329087/1000000), (13323121/10000000), (12927793/10000000)⟩,
     ⟨(539383/2500000), (3401683/5000000), (1900927/2500000)⟩],
    .empty⟩

theorem checked1160 : row1160.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row1161 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(409047/1250000), (6595339/5000000), (3243013/2500000)⟩,
     ⟨(1079303/5000000), (3352661/5000000), (7520381/10000000)⟩],
    .empty⟩

theorem checked1161 : row1161.check Seed.band02.val.rho (Seed.band02.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed082 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1148, checked1148⟩
  | ⟨1, _⟩ => ⟨row1149, checked1149⟩
  | ⟨2, _⟩ => ⟨row1150, checked1150⟩
  | ⟨3, _⟩ => ⟨row1151, checked1151⟩
  | ⟨4, _⟩ => ⟨row1152, checked1152⟩
  | ⟨5, _⟩ => ⟨row1153, checked1153⟩
  | ⟨6, _⟩ => ⟨row1154, checked1154⟩
  | ⟨7, _⟩ => ⟨row1155, checked1155⟩
  | ⟨8, _⟩ => ⟨row1156, checked1156⟩
  | ⟨9, _⟩ => ⟨row1157, checked1157⟩
  | ⟨10, _⟩ => ⟨row1158, checked1158⟩
  | ⟨11, _⟩ => ⟨row1159, checked1159⟩
  | ⟨12, _⟩ => ⟨row1160, checked1160⟩
  | ⟨13, _⟩ => ⟨row1161, checked1161⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
