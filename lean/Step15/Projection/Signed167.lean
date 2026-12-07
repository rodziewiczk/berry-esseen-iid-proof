module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10890859/10000000), (17606819/10000000), (5213077/2000000)⟩],
    .empty⟩

theorem checked2338 : row2338.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2730213/2500000), (17318723/10000000), (25971007/10000000)⟩],
    .empty⟩

theorem checked2339 : row2339.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10942147/10000000), (4246623/2500000), (25859243/10000000)⟩],
    .empty⟩

theorem checked2340 : row2340.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2184819/2000000), (4156521/2500000), (5141337/2000000)⟩],
    .empty⟩

theorem checked2341 : row2341.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10877811/10000000), (16248081/10000000), (510459/200000)⟩],
    .empty⟩

theorem checked2342 : row2342.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2174589/2000000), (994819/625000), (25362869/10000000)⟩],
    .empty⟩

theorem checked2343 : row2343.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10829407/10000000), (15559187/10000000), (3145553/1250000)⟩],
    .empty⟩

theorem checked2344 : row2344.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10777609/10000000), (7601293/5000000), (24951781/10000000)⟩],
    .empty⟩

theorem checked2345 : row2345.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1069923/1000000), (7415667/5000000), (6177813/2500000)⟩],
    .empty⟩

theorem checked2346 : row2346.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2132093/2000000), (1814631/1250000), (12247033/5000000)⟩],
    .empty⟩

theorem checked2347 : row2347.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2646099/2500000), (3544537/2500000), (6060367/2500000)⟩,
     ⟨(3558737/5000000), (9334059/10000000), (14613357/10000000)⟩],
    .empty⟩

theorem checked2348 : row2348.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26209/25000), (13825863/10000000), (11981759/5000000)⟩,
     ⟨(7069711/10000000), (2278909/2500000), (14440873/10000000)⟩],
    .empty⟩

theorem checked2349 : row2349.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5196217/5000000), (6745301/5000000), (5921689/2500000)⟩,
     ⟨(3512927/5000000), (8900449/10000000), (14281111/10000000)⟩],
    .empty⟩

theorem checked2350 : row2350.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2351 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1008363/1000000), (1639839/1250000), (1437689/625000)⟩],
    .empty⟩

theorem checked2351 : row2351.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed167 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2338, checked2338⟩
  | ⟨1, _⟩ => ⟨row2339, checked2339⟩
  | ⟨2, _⟩ => ⟨row2340, checked2340⟩
  | ⟨3, _⟩ => ⟨row2341, checked2341⟩
  | ⟨4, _⟩ => ⟨row2342, checked2342⟩
  | ⟨5, _⟩ => ⟨row2343, checked2343⟩
  | ⟨6, _⟩ => ⟨row2344, checked2344⟩
  | ⟨7, _⟩ => ⟨row2345, checked2345⟩
  | ⟨8, _⟩ => ⟨row2346, checked2346⟩
  | ⟨9, _⟩ => ⟨row2347, checked2347⟩
  | ⟨10, _⟩ => ⟨row2348, checked2348⟩
  | ⟨11, _⟩ => ⟨row2349, checked2349⟩
  | ⟨12, _⟩ => ⟨row2350, checked2350⟩
  | ⟨13, _⟩ => ⟨row2351, checked2351⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
