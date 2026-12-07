module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(27119381/10000000), (2237447/1250000), (11532077/2500000)⟩,
     ⟨(145526/78125), (936207/625000), (1944031/625000)⟩],
    .empty⟩

theorem checked4480 : row4480.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13499691/5000000), (17835443/10000000), (22927737/5000000)⟩,
     ⟨(465363/250000), (14927613/10000000), (15470951/5000000)⟩],
    .empty⟩

theorem checked4481 : row4481.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3360247/1250000), (17722163/10000000), (9116851/2000000)⟩,
     ⟨(1860283/1000000), (1854387/1250000), (30782277/10000000)⟩],
    .empty⟩

theorem checked4482 : row4482.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26801293/10000000), (3522103/2000000), (22666269/5000000)⟩,
     ⟨(9297177/5000000), (14724249/10000000), (239353/78125)⟩],
    .empty⟩

theorem checked4483 : row4483.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26680651/10000000), (109213/62500), (45060121/10000000)⟩,
     ⟨(3716157/2000000), (912677/625000), (30478343/10000000)⟩],
    .empty⟩

theorem checked4484 : row4484.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26554843/10000000), (17335557/10000000), (44785251/10000000)⟩,
     ⟨(18549407/10000000), (7238511/5000000), (15148467/5000000)⟩],
    .empty⟩

theorem checked4485 : row4485.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26468963/10000000), (2153013/1250000), (2783221/625000)⟩,
     ⟨(18506381/10000000), (3588151/2500000), (30108297/10000000)⟩],
    .empty⟩

theorem checked4486 : row4486.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13171927/5000000), (8544241/5000000), (11064383/2500000)⟩,
     ⟨(3691509/2000000), (1778207/1250000), (239239/80000)⟩],
    .empty⟩

theorem checked4487 : row4487.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26213989/10000000), (8475511/5000000), (43981287/10000000)⟩,
     ⟨(4601303/2500000), (14098383/10000000), (7424617/2500000)⟩],
    .empty⟩

theorem checked4488 : row4488.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2608627/1000000), (16816161/10000000), (10926603/2500000)⟩,
     ⟨(1835327/1000000), (13973287/10000000), (29493439/10000000)⟩],
    .empty⟩

theorem checked4489 : row4489.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5198781/2000000), (16705149/10000000), (1086257/250000)⟩,
     ⟨(18304231/10000000), (13852239/10000000), (29301377/10000000)⟩],
    .empty⟩

theorem checked4490 : row4490.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5145639/2000000), (3314167/2000000), (537323/125000)⟩,
     ⟨(3629567/2000000), (1370887/1000000), (14433331/5000000)⟩],
    .empty⟩

theorem checked4491 : row4491.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12714647/5000000), (657397/400000), (42477393/10000000)⟩,
     ⟨(8985259/5000000), (2712741/2000000), (7095877/2500000)⟩],
    .empty⟩

theorem checked4492 : row4492.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(25130263/10000000), (16301447/10000000), (10491297/2500000)⟩,
     ⟨(17791653/10000000), (13420197/10000000), (5579693/2000000)⟩],
    .empty⟩

theorem checked4493 : row4493.check Seed.band10.val.rho (Seed.band10.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed320 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4480, checked4480⟩
  | ⟨1, _⟩ => ⟨row4481, checked4481⟩
  | ⟨2, _⟩ => ⟨row4482, checked4482⟩
  | ⟨3, _⟩ => ⟨row4483, checked4483⟩
  | ⟨4, _⟩ => ⟨row4484, checked4484⟩
  | ⟨5, _⟩ => ⟨row4485, checked4485⟩
  | ⟨6, _⟩ => ⟨row4486, checked4486⟩
  | ⟨7, _⟩ => ⟨row4487, checked4487⟩
  | ⟨8, _⟩ => ⟨row4488, checked4488⟩
  | ⟨9, _⟩ => ⟨row4489, checked4489⟩
  | ⟨10, _⟩ => ⟨row4490, checked4490⟩
  | ⟨11, _⟩ => ⟨row4491, checked4491⟩
  | ⟨12, _⟩ => ⟨row4492, checked4492⟩
  | ⟨13, _⟩ => ⟨row4493, checked4493⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
