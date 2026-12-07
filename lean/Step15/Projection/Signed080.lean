module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(787411/2000000), (14374283/10000000), (5981811/5000000)⟩],
    .empty⟩

theorem checked1120 : row1120.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3912007/10000000), (14253219/10000000), (1205839/1000000)⟩],
    .empty⟩

theorem checked1121 : row1121.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3858091/10000000), (14024007/10000000), (1518111/1250000)⟩],
    .empty⟩

theorem checked1122 : row1122.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3803881/10000000), (3448427/2500000), (3055773/2500000)⟩],
    .empty⟩

theorem checked1123 : row1123.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1874723/5000000), (1695301/1250000), (2458599/2000000)⟩],
    .empty⟩

theorem checked1124 : row1124.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3694853/10000000), (13330193/10000000), (2470921/2000000)⟩],
    .empty⟩

theorem checked1125 : row1125.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(731/2000), (13120339/10000000), (2485149/2000000)⟩],
    .empty⟩

theorem checked1126 : row1126.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3637943/10000000), (406337/312500), (12583593/10000000)⟩,
     ⟨(523831/2500000), (102833/156250), (1432287/2000000)⟩],
    .empty⟩

theorem checked1127 : row1127.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(362069/1000000), (12886867/10000000), (6369861/5000000)⟩,
     ⟨(2127279/10000000), (3243271/5000000), (725879/1000000)⟩],
    .empty⟩

theorem checked1128 : row1128.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1817227/5000000), (510681/400000), (12888353/10000000)⟩,
     ⟨(67197/312500), (1279011/2000000), (456403/625000)⟩],
    .empty⟩

theorem checked1129 : row1129.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(28742/78125), (6321681/5000000), (101792/78125)⟩,
     ⟨(2172027/10000000), (3153549/5000000), (3670209/5000000)⟩],
    .empty⟩

theorem checked1130 : row1130.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3722019/10000000), (782249/625000), (13162689/10000000)⟩,
     ⟨(2192947/10000000), (48581/78125), (7373977/10000000)⟩],
    .empty⟩

theorem checked1131 : row1131.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1132 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3763477/10000000), (12385003/10000000), (3322051/2500000)⟩,
     ⟨(221303/1000000), (6128953/10000000), (7403079/10000000)⟩],
    .empty⟩

theorem checked1132 : row1132.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1133 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1889639/5000000), (12250537/10000000), (6655433/5000000)⟩,
     ⟨(2215733/10000000), (1206917/2000000), (7340313/10000000)⟩],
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

end Sharp.Step15.Projection
