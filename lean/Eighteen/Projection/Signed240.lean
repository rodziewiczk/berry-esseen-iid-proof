module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2828233/5000000), (4490293/2500000), (16341129/10000000)⟩],
    .empty⟩

theorem checked3360 : row3360.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2822351/5000000), (17737471/10000000), (2082393/1250000)⟩],
    .empty⟩

theorem checked3361 : row3361.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5567811/10000000), (17306893/10000000), (16932789/10000000)⟩],
    .empty⟩

theorem checked3362 : row3362.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1103211/2000000), (421069/250000), (17137191/10000000)⟩],
    .empty⟩

theorem checked3363 : row3363.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5623167/10000000), (2050103/1250000), (2166003/1250000)⟩],
    .empty⟩

theorem checked3364 : row3364.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5694831/10000000), (1990667/1250000), (8725299/5000000)⟩],
    .empty⟩

theorem checked3365 : row3365.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5785119/10000000), (7742751/5000000), (439113/250000)⟩],
    .empty⟩

theorem checked3366 : row3366.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5910519/10000000), (379661/250000), (8906803/5000000)⟩],
    .empty⟩

theorem checked3367 : row3367.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1207687/2000000), (1494931/1000000), (18131511/10000000)⟩],
    .empty⟩

theorem checked3368 : row3368.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3077777/5000000), (14693923/10000000), (18413697/10000000)⟩],
    .empty⟩

theorem checked3369 : row3369.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(311809/500000), (14393481/10000000), (1863517/1000000)⟩],
    .empty⟩

theorem checked3370 : row3370.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1582269/2500000), (3526009/2500000), (9422309/5000000)⟩],
    .empty⟩

theorem checked3371 : row3371.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(256353/400000), (6903681/5000000), (19017053/10000000)⟩],
    .empty⟩

theorem checked3372 : row3372.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3373 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(399523/625000), (336781/250000), (18975049/10000000)⟩],
    .empty⟩

theorem checked3373 : row3373.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed240 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3360, checked3360⟩
  | ⟨1, _⟩ => ⟨row3361, checked3361⟩
  | ⟨2, _⟩ => ⟨row3362, checked3362⟩
  | ⟨3, _⟩ => ⟨row3363, checked3363⟩
  | ⟨4, _⟩ => ⟨row3364, checked3364⟩
  | ⟨5, _⟩ => ⟨row3365, checked3365⟩
  | ⟨6, _⟩ => ⟨row3366, checked3366⟩
  | ⟨7, _⟩ => ⟨row3367, checked3367⟩
  | ⟨8, _⟩ => ⟨row3368, checked3368⟩
  | ⟨9, _⟩ => ⟨row3369, checked3369⟩
  | ⟨10, _⟩ => ⟨row3370, checked3370⟩
  | ⟨11, _⟩ => ⟨row3371, checked3371⟩
  | ⟨12, _⟩ => ⟨row3372, checked3372⟩
  | ⟨13, _⟩ => ⟨row3373, checked3373⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
