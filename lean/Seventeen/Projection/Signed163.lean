module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(371369/312500), (16593697/10000000), (15441953/5000000)⟩],
    .empty⟩

theorem checked2282 : row2282.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row2283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11847529/10000000), (16433971/10000000), (15347147/5000000)⟩],
    .empty⟩

theorem checked2283 : row2283.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row2284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(184491/156250), (16202023/10000000), (30498089/10000000)⟩],
    .empty⟩

theorem checked2284 : row2284.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row2285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(92078/78125), (15993937/10000000), (15157117/5000000)⟩],
    .empty⟩

theorem checked2285 : row2285.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row2286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(91589/78125), (15747957/10000000), (7523201/2500000)⟩],
    .empty⟩

theorem checked2286 : row2286.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row2287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(233883/200000), (3108907/2000000), (29896173/10000000)⟩],
    .empty⟩

theorem checked2287 : row2287.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row2288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11638867/10000000), (15324051/10000000), (29674899/10000000)⟩],
    .empty⟩

theorem checked2288 : row2288.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row2289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1445817/1250000), (7545499/5000000), (7359163/2500000)⟩],
    .empty⟩

theorem checked2289 : row2289.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row2290 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11504257/10000000), (14872027/10000000), (730101/250000)⟩],
    .empty⟩

theorem checked2290 : row2290.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row2291 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2292041/2000000), (14675041/10000000), (28983887/10000000)⟩],
    .empty⟩

theorem checked2291 : row2291.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row2292 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11391021/10000000), (7228761/5000000), (14370177/5000000)⟩],
    .empty⟩

theorem checked2292 : row2292.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row2293 : ProjectionRecord :=
  ⟨.defect,
    [⟨(565317/500000), (1778621/1250000), (28481539/10000000)⟩],
    .empty⟩

theorem checked2293 : row2293.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row2294 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2236353/2000000), (3503343/2500000), (28114699/10000000)⟩],
    .empty⟩

theorem checked2294 : row2294.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row2295 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2739769/2500000), (430877/312500), (86051/31250)⟩],
    .empty⟩

theorem checked2295 : row2295.check Seed.band05.val.rho (Seed.band05.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed163 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2282, checked2282⟩
  | ⟨1, _⟩ => ⟨row2283, checked2283⟩
  | ⟨2, _⟩ => ⟨row2284, checked2284⟩
  | ⟨3, _⟩ => ⟨row2285, checked2285⟩
  | ⟨4, _⟩ => ⟨row2286, checked2286⟩
  | ⟨5, _⟩ => ⟨row2287, checked2287⟩
  | ⟨6, _⟩ => ⟨row2288, checked2288⟩
  | ⟨7, _⟩ => ⟨row2289, checked2289⟩
  | ⟨8, _⟩ => ⟨row2290, checked2290⟩
  | ⟨9, _⟩ => ⟨row2291, checked2291⟩
  | ⟨10, _⟩ => ⟨row2292, checked2292⟩
  | ⟨11, _⟩ => ⟨row2293, checked2293⟩
  | ⟨12, _⟩ => ⟨row2294, checked2294⟩
  | ⟨13, _⟩ => ⟨row2295, checked2295⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
