module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(173409/200000), (8556247/5000000), (2563131/1000000)⟩],
    .empty⟩

theorem checked2338 : row2338.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8693329/10000000), (8419929/5000000), (2553657/1000000)⟩],
    .empty⟩

theorem checked2339 : row2339.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8688087/10000000), (3298719/2000000), (6350891/2500000)⟩],
    .empty⟩

theorem checked2340 : row2340.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4347991/5000000), (16170713/10000000), (5054603/2000000)⟩],
    .empty⟩

theorem checked2341 : row2341.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2165337/2500000), (15807719/10000000), (12545929/5000000)⟩],
    .empty⟩

theorem checked2342 : row2342.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4317021/5000000), (3092367/2000000), (6227161/2500000)⟩],
    .empty⟩

theorem checked2343 : row2343.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8619621/10000000), (3027897/2000000), (1236447/500000)⟩],
    .empty⟩

theorem checked2344 : row2344.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(857783/1000000), (14797111/10000000), (6128727/2500000)⟩],
    .empty⟩

theorem checked2345 : row2345.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1703139/2000000), (1806517/1250000), (12136897/5000000)⟩],
    .empty⟩

theorem checked2346 : row2346.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8460059/10000000), (141227/100000), (24031331/10000000)⟩],
    .empty⟩

theorem checked2347 : row2347.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4192797/5000000), (3445289/2500000), (4752797/2000000)⟩],
    .empty⟩

theorem checked2348 : row2348.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4158371/5000000), (13454231/10000000), (23495069/10000000)⟩],
    .empty⟩

theorem checked2349 : row2349.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4120783/5000000), (6564439/5000000), (580341/250000)⟩],
    .empty⟩

theorem checked2350 : row2350.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2001863/2500000), (12793397/10000000), (4506311/2000000)⟩],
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

end Sharp.Eighteen.Projection
