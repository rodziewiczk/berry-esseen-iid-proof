module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(280879/500000), (6729937/5000000), (3931733/2000000)⟩],
    .empty⟩

theorem checked490 : row490.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5601641/10000000), (13417759/10000000), (19621837/10000000)⟩],
    .empty⟩

theorem checked491 : row491.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5603781/10000000), (13365891/10000000), (19606393/10000000)⟩],
    .empty⟩

theorem checked492 : row492.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5605543/10000000), (13280467/10000000), (19589623/10000000)⟩],
    .empty⟩

theorem checked493 : row493.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(224277/400000), (1649391/1250000), (1223221/625000)⟩],
    .empty⟩

theorem checked494 : row494.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2803963/5000000), (13109881/10000000), (1222009/625000)⟩],
    .empty⟩

theorem checked495 : row495.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1121709/2000000), (1628091/1250000), (3906291/2000000)⟩],
    .empty⟩

theorem checked496 : row496.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(280439/500000), (517587/400000), (19509481/10000000)⟩],
    .empty⟩

theorem checked497 : row497.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5608631/10000000), (6427363/5000000), (2435779/1250000)⟩],
    .empty⟩

theorem checked498 : row498.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5584859/10000000), (6371093/5000000), (9716747/5000000)⟩],
    .empty⟩

theorem checked499 : row499.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5583941/10000000), (1582639/1250000), (19407767/10000000)⟩],
    .empty⟩

theorem checked500 : row500.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2791319/5000000), (3145031/2500000), (9690397/5000000)⟩],
    .empty⟩

theorem checked501 : row501.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2781383/5000000), (12499227/10000000), (19285459/10000000)⟩],
    .empty⟩

theorem checked502 : row502.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5534621/10000000), (12418423/10000000), (19159569/10000000)⟩],
    .empty⟩

theorem checked503 : row503.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed035 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row490, checked490⟩
  | ⟨1, _⟩ => ⟨row491, checked491⟩
  | ⟨2, _⟩ => ⟨row492, checked492⟩
  | ⟨3, _⟩ => ⟨row493, checked493⟩
  | ⟨4, _⟩ => ⟨row494, checked494⟩
  | ⟨5, _⟩ => ⟨row495, checked495⟩
  | ⟨6, _⟩ => ⟨row496, checked496⟩
  | ⟨7, _⟩ => ⟨row497, checked497⟩
  | ⟨8, _⟩ => ⟨row498, checked498⟩
  | ⟨9, _⟩ => ⟨row499, checked499⟩
  | ⟨10, _⟩ => ⟨row500, checked500⟩
  | ⟨11, _⟩ => ⟨row501, checked501⟩
  | ⟨12, _⟩ => ⟨row502, checked502⟩
  | ⟨13, _⟩ => ⟨row503, checked503⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
