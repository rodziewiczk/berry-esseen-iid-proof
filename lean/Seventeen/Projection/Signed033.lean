module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(619573/1000000), (1331097/1000000), (1317253/625000)⟩],
    .empty⟩

theorem checked462 : row462.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3098191/5000000), (6650041/5000000), (10530133/5000000)⟩],
    .empty⟩

theorem checked463 : row463.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6196859/10000000), (1328867/1000000), (21043919/10000000)⟩],
    .empty⟩

theorem checked464 : row464.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(38587/62500), (13245059/10000000), (10499779/5000000)⟩],
    .empty⟩

theorem checked465 : row465.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1543511/2500000), (3297799/2500000), (10491061/5000000)⟩],
    .empty⟩

theorem checked466 : row466.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6173991/10000000), (2627221/2000000), (20964131/10000000)⟩],
    .empty⟩

theorem checked467 : row467.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6173763/10000000), (13082673/10000000), (20945587/10000000)⟩],
    .empty⟩

theorem checked468 : row468.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6173357/10000000), (6515031/5000000), (10463247/5000000)⟩],
    .empty⟩

theorem checked469 : row469.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(771597/1250000), (12977491/10000000), (4181371/2000000)⟩],
    .empty⟩

theorem checked470 : row470.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6172017/10000000), (12924963/10000000), (20886673/10000000)⟩],
    .empty⟩

theorem checked471 : row471.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3082921/5000000), (12872479/10000000), (4169459/2000000)⟩],
    .empty⟩

theorem checked472 : row472.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(384179/625000), (6410019/5000000), (1038119/500000)⟩],
    .empty⟩

theorem checked473 : row473.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6109601/10000000), (318601/250000), (20655601/10000000)⟩],
    .empty⟩

theorem checked474 : row474.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3045167/5000000), (1586463/1250000), (20569647/10000000)⟩],
    .empty⟩

theorem checked475 : row475.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed033 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row462, checked462⟩
  | ⟨1, _⟩ => ⟨row463, checked463⟩
  | ⟨2, _⟩ => ⟨row464, checked464⟩
  | ⟨3, _⟩ => ⟨row465, checked465⟩
  | ⟨4, _⟩ => ⟨row466, checked466⟩
  | ⟨5, _⟩ => ⟨row467, checked467⟩
  | ⟨6, _⟩ => ⟨row468, checked468⟩
  | ⟨7, _⟩ => ⟨row469, checked469⟩
  | ⟨8, _⟩ => ⟨row470, checked470⟩
  | ⟨9, _⟩ => ⟨row471, checked471⟩
  | ⟨10, _⟩ => ⟨row472, checked472⟩
  | ⟨11, _⟩ => ⟨row473, checked473⟩
  | ⟨12, _⟩ => ⟨row474, checked474⟩
  | ⟨13, _⟩ => ⟨row475, checked475⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
