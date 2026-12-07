module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3741089/5000000), (17168919/10000000), (5755717/2500000)⟩],
    .empty⟩

theorem checked2366 : row2366.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1880529/2500000), (4216849/2500000), (2299747/1000000)⟩],
    .empty⟩

theorem checked2367 : row2367.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(944261/1250000), (3301671/2000000), (11474439/5000000)⟩],
    .empty⟩

theorem checked2368 : row2368.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1511461/2000000), (1007767/625000), (22856963/10000000)⟩],
    .empty⟩

theorem checked2369 : row2369.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7572937/10000000), (15763727/10000000), (22764419/10000000)⟩],
    .empty⟩

theorem checked2370 : row2370.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7545249/10000000), (960123/625000), (5653981/2500000)⟩],
    .empty⟩

theorem checked2371 : row2371.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(754431/1000000), (750059/500000), (11241217/5000000)⟩],
    .empty⟩

theorem checked2372 : row2372.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(187871/250000), (292341/200000), (22309389/10000000)⟩],
    .empty⟩

theorem checked2373 : row2373.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7477357/10000000), (14241537/10000000), (172796/78125)⟩],
    .empty⟩

theorem checked2374 : row2374.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7418609/10000000), (6929439/5000000), (21895463/10000000)⟩],
    .empty⟩

theorem checked2375 : row2375.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3682719/5000000), (13492277/10000000), (21669023/10000000)⟩],
    .empty⟩

theorem checked2376 : row2376.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7324203/10000000), (13149017/10000000), (21445149/10000000)⟩],
    .empty⟩

theorem checked2377 : row2377.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1444869/2000000), (1593721/1250000), (10577629/5000000)⟩],
    .empty⟩

theorem checked2378 : row2378.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7034761/10000000), (6194071/5000000), (20563897/10000000)⟩],
    .empty⟩

theorem checked2379 : row2379.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed169 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2366, checked2366⟩
  | ⟨1, _⟩ => ⟨row2367, checked2367⟩
  | ⟨2, _⟩ => ⟨row2368, checked2368⟩
  | ⟨3, _⟩ => ⟨row2369, checked2369⟩
  | ⟨4, _⟩ => ⟨row2370, checked2370⟩
  | ⟨5, _⟩ => ⟨row2371, checked2371⟩
  | ⟨6, _⟩ => ⟨row2372, checked2372⟩
  | ⟨7, _⟩ => ⟨row2373, checked2373⟩
  | ⟨8, _⟩ => ⟨row2374, checked2374⟩
  | ⟨9, _⟩ => ⟨row2375, checked2375⟩
  | ⟨10, _⟩ => ⟨row2376, checked2376⟩
  | ⟨11, _⟩ => ⟨row2377, checked2377⟩
  | ⟨12, _⟩ => ⟨row2378, checked2378⟩
  | ⟨13, _⟩ => ⟨row2379, checked2379⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
