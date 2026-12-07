module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(655441/1250000), (417927/312500), (783213/400000)⟩],
    .empty⟩

theorem checked490 : row490.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1045893/2000000), (3333251/2500000), (9772427/5000000)⟩],
    .empty⟩

theorem checked491 : row491.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5231477/10000000), (13281263/10000000), (976479/500000)⟩],
    .empty⟩

theorem checked492 : row492.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5233133/10000000), (6597973/5000000), (9756489/5000000)⟩],
    .empty⟩

theorem checked493 : row493.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(523443/1000000), (3277679/2500000), (19495057/10000000)⟩],
    .empty⟩

theorem checked494 : row494.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(654421/1250000), (13025577/10000000), (4868957/2500000)⟩],
    .empty⟩

theorem checked495 : row495.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2617973/5000000), (2588107/2000000), (194553/100000)⟩],
    .empty⟩

theorem checked496 : row496.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2618081/5000000), (12855593/10000000), (3886697/2000000)⟩],
    .empty⟩

theorem checked497 : row497.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(327251/625000), (12773999/10000000), (2426299/1250000)⟩],
    .empty⟩

theorem checked498 : row498.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(40743/78125), (12663969/10000000), (4839913/2500000)⟩],
    .empty⟩

theorem checked499 : row499.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5214233/10000000), (12583003/10000000), (9667037/5000000)⟩],
    .empty⟩

theorem checked500 : row500.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5212999/10000000), (100017/80000), (19307247/10000000)⟩],
    .empty⟩

theorem checked501 : row501.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(259713/500000), (12421337/10000000), (9605977/5000000)⟩],
    .empty⟩

theorem checked502 : row502.check Seed.band01.val.rho (Seed.band01.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5167723/10000000), (6170323/5000000), (19086059/10000000)⟩],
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

end Sharp.Eighteen.Projection
