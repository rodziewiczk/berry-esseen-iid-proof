module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7225143/10000000), (13535981/10000000), (10639211/5000000)⟩],
    .empty⟩

theorem checked462 : row462.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7225907/10000000), (2704969/2000000), (10631183/5000000)⟩],
    .empty⟩

theorem checked463 : row463.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7226471/10000000), (6756593/5000000), (5311437/2500000)⟩],
    .empty⟩

theorem checked464 : row464.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(359783/500000), (13464149/10000000), (21196507/10000000)⟩],
    .empty⟩

theorem checked465 : row465.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7195823/10000000), (3352517/2500000), (2117881/1000000)⟩],
    .empty⟩

theorem checked466 : row466.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1439157/2000000), (6677379/5000000), (264507/125000)⟩,
     ⟨(5319449/10000000), (888563/1000000), (1620219/1250000)⟩],
    .empty⟩

theorem checked467 : row467.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7195547/10000000), (13299499/10000000), (33034/15625)⟩,
     ⟨(665263/1250000), (1771607/2000000), (12971909/10000000)⟩],
    .empty⟩

theorem checked468 : row468.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7195107/10000000), (6622147/5000000), (10561207/5000000)⟩,
     ⟨(5324711/10000000), (1103797/1250000), (519271/400000)⟩],
    .empty⟩

theorem checked469 : row469.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3597233/5000000), (6594571/5000000), (21102523/10000000)⟩,
     ⟨(1331817/2500000), (8802653/10000000), (259827/200000)⟩],
    .empty⟩

theorem checked470 : row470.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(57549/80000), (6567023/5000000), (5270523/2500000)⟩,
     ⟨(665681/1250000), (8771261/10000000), (12982249/10000000)⟩],
    .empty⟩

theorem checked471 : row471.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3593309/5000000), (13080671/10000000), (1052127/500000)⟩,
     ⟨(2660063/5000000), (8737017/10000000), (2591671/2000000)⟩],
    .empty⟩

theorem checked472 : row472.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3582519/5000000), (6514009/5000000), (2619703/1250000)⟩,
     ⟨(1326769/2500000), (4350301/5000000), (12901657/10000000)⟩],
    .empty⟩

theorem checked473 : row473.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7119579/10000000), (12948623/10000000), (10423947/5000000)⟩,
     ⟨(264533/500000), (4329871/5000000), (3209091/2500000)⟩],
    .empty⟩

theorem checked474 : row474.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1774417/2500000), (6448037/5000000), (2595243/1250000)⟩,
     ⟨(1054939/2000000), (4310277/5000000), (6388117/5000000)⟩],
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

end Sharp.Step15.Projection
