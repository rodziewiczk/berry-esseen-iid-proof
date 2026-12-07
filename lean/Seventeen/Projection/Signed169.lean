module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(501791/625000), (17282841/10000000), (23125441/10000000)⟩],
    .empty⟩

theorem checked2366 : row2366.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4035537/5000000), (16980803/10000000), (23099003/10000000)⟩],
    .empty⟩

theorem checked2367 : row2367.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8105051/10000000), (16621341/10000000), (23049427/10000000)⟩],
    .empty⟩

theorem checked2368 : row2368.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1621427/2000000), (8117733/5000000), (22955353/10000000)⟩],
    .empty⟩

theorem checked2369 : row2369.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(812379/1000000), (3174901/2000000), (11430973/5000000)⟩],
    .empty⟩

theorem checked2370 : row2370.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8092537/10000000), (3867613/2500000), (283887/125000)⟩],
    .empty⟩

theorem checked2371 : row2371.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4045809/5000000), (3777311/2500000), (22576719/10000000)⟩],
    .empty⟩

theorem checked2372 : row2372.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8059071/10000000), (14723351/10000000), (22401793/10000000)⟩],
    .empty⟩

theorem checked2373 : row2373.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4009019/5000000), (1434203/1000000), (11104241/5000000)⟩],
    .empty⟩

theorem checked2374 : row2374.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3976923/5000000), (2791423/2000000), (21983799/10000000)⟩],
    .empty⟩

theorem checked2375 : row2375.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3948099/5000000), (6794409/5000000), (21755679/10000000)⟩],
    .empty⟩

theorem checked2376 : row2376.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7852517/10000000), (1655637/1250000), (10765649/5000000)⟩],
    .empty⟩

theorem checked2377 : row2377.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(387171/500000), (12842313/10000000), (21238183/10000000)⟩],
    .empty⟩

theorem checked2378 : row2378.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3770549/5000000), (1559873/1250000), (20645907/10000000)⟩],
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

end Sharp.Seventeen.Projection
