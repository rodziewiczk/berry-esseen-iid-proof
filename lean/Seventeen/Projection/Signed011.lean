module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(330431/1250000), (609561/500000), (2948023/2500000)⟩],
    .empty⟩

theorem checked154 : row154.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2640147/10000000), (12172167/10000000), (11811871/10000000)⟩],
    .empty⟩

theorem checked155 : row155.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(656269/2500000), (1510331/1250000), (5915189/5000000)⟩],
    .empty⟩

theorem checked156 : row156.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2610031/10000000), (479723/400000), (2369523/2000000)⟩],
    .empty⟩

theorem checked157 : row157.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2600343/10000000), (11903453/10000000), (2372717/2000000)⟩],
    .empty⟩

theorem checked158 : row158.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(130121/500000), (2953447/2500000), (1187829/1000000)⟩,
     ⟨(441499/2500000), (788851/1250000), (1770559/2500000)⟩],
    .empty⟩

theorem checked159 : row159.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1302161/5000000), (2344817/2000000), (11891731/10000000)⟩,
     ⟨(1765507/10000000), (6264709/10000000), (710299/1000000)⟩],
    .empty⟩

theorem checked160 : row160.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(521209/2000000), (232687/200000), (11903911/10000000)⟩,
     ⟨(1765027/10000000), (3106731/5000000), (7123339/10000000)⟩],
    .empty⟩

theorem checked161 : row161.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2607583/10000000), (2886147/2500000), (5957417/5000000)⟩,
     ⟨(220569/1250000), (6162147/10000000), (3571639/5000000)⟩],
    .empty⟩

theorem checked162 : row162.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2608933/10000000), (11454807/10000000), (11924503/10000000)⟩,
     ⟨(88077/500000), (611077/1000000), (1428457/2000000)⟩],
    .empty⟩

theorem checked163 : row163.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296189/5000000), (11334121/10000000), (11902641/10000000)⟩,
     ⟨(1757899/10000000), (6057687/10000000), (3567979/5000000)⟩],
    .empty⟩

theorem checked164 : row164.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296669/5000000), (11244261/10000000), (5954931/5000000)⟩,
     ⟨(219321/1250000), (6006217/10000000), (7132583/10000000)⟩],
    .empty⟩

theorem checked165 : row165.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1297049/5000000), (11154397/10000000), (11915837/10000000)⟩,
     ⟨(1751167/10000000), (2977351/5000000), (7128751/10000000)⟩],
    .empty⟩

theorem checked166 : row166.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2582843/10000000), (1383067/1250000), (3704/3125)⟩,
     ⟨(1741337/10000000), (1475423/2500000), (7074829/10000000)⟩],
    .empty⟩

theorem checked167 : row167.check Seed.band00.val.rho (Seed.band00.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed011 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row154, checked154⟩
  | ⟨1, _⟩ => ⟨row155, checked155⟩
  | ⟨2, _⟩ => ⟨row156, checked156⟩
  | ⟨3, _⟩ => ⟨row157, checked157⟩
  | ⟨4, _⟩ => ⟨row158, checked158⟩
  | ⟨5, _⟩ => ⟨row159, checked159⟩
  | ⟨6, _⟩ => ⟨row160, checked160⟩
  | ⟨7, _⟩ => ⟨row161, checked161⟩
  | ⟨8, _⟩ => ⟨row162, checked162⟩
  | ⟨9, _⟩ => ⟨row163, checked163⟩
  | ⟨10, _⟩ => ⟨row164, checked164⟩
  | ⟨11, _⟩ => ⟨row165, checked165⟩
  | ⟨12, _⟩ => ⟨row166, checked166⟩
  | ⟨13, _⟩ => ⟨row167, checked167⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
