module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3360 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7297227/10000000), (736777/400000), (8408751/5000000)⟩],
    .empty⟩

theorem checked3360 : row3360.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3361 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3645697/5000000), (3639787/2000000), (17132919/10000000)⟩],
    .empty⟩

theorem checked3361 : row3361.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3362 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7205341/10000000), (4443171/2500000), (8701457/5000000)⟩],
    .empty⟩

theorem checked3362 : row3362.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3363 : ProjectionRecord :=
  ⟨.defect,
    [⟨(285373/400000), (8654057/5000000), (17599111/10000000)⟩],
    .empty⟩

theorem checked3363 : row3363.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3364 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7271507/10000000), (2109031/1250000), (8894233/5000000)⟩],
    .empty⟩

theorem checked3364 : row3364.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3365 : ProjectionRecord :=
  ⟨.defect,
    [⟨(114963/156250), (3279329/2000000), (8951879/5000000)⟩],
    .empty⟩

theorem checked3365 : row3365.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1494613/2000000), (15961597/10000000), (18015619/10000000)⟩],
    .empty⟩

theorem checked3366 : row3366.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(762503/1000000), (24474/15625), (1141199/625000)⟩],
    .empty⟩

theorem checked3367 : row3367.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3889917/5000000), (15428647/10000000), (18573189/10000000)⟩],
    .empty⟩

theorem checked3368 : row3368.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(495099/625000), (7587863/5000000), (942593/500000)⟩,
     ⟨(4364067/10000000), (7964821/10000000), (52301/50000)⟩],
    .empty⟩

theorem checked3369 : row3369.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1001569/1250000), (14872821/10000000), (19065563/10000000)⟩,
     ⟨(21999/50000), (1550103/2000000), (2089023/2000000)⟩],
    .empty⟩

theorem checked3370 : row3370.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8125019/10000000), (2917167/2000000), (19272279/10000000)⟩,
     ⟨(177141/400000), (753473/1000000), (10412191/10000000)⟩],
    .empty⟩

theorem checked3371 : row3371.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1644319/2000000), (7141651/5000000), (19442349/10000000)⟩,
     ⟨(1111639/2500000), (1462703/2000000), (10351971/10000000)⟩],
    .empty⟩

theorem checked3372 : row3372.check Seed.band07.val.rho (Seed.band07.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3373 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4096889/5000000), (13933911/10000000), (969713/500000)⟩],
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

end Sharp.Step15.Projection
