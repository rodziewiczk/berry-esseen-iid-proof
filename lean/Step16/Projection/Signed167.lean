module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2338 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2007571/2000000), (17440927/10000000), (25914379/10000000)⟩],
    .empty⟩

theorem checked2338 : row2338.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2339 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2012353/2000000), (2144789/1250000), (2581147/1000000)⟩],
    .empty⟩

theorem checked2339 : row2339.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2340 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10050697/10000000), (4200019/2500000), (12834053/5000000)⟩],
    .empty⟩

theorem checked2340 : row2340.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2341 : ProjectionRecord :=
  ⟨.defect,
    [⟨(502887/500000), (4117153/2500000), (25530141/10000000)⟩],
    .empty⟩

theorem checked2341 : row2341.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2342 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1251537/1250000), (8046771/5000000), (25338461/10000000)⟩],
    .empty⟩

theorem checked2342 : row2342.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2343 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10002551/10000000), (7881541/5000000), (25167871/10000000)⟩],
    .empty⟩

theorem checked2343 : row2343.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4979231/5000000), (7703733/5000000), (6240007/2500000)⟩],
    .empty⟩

theorem checked2344 : row2344.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9906437/10000000), (7526569/5000000), (494751/200000)⟩],
    .empty⟩

theorem checked2345 : row2345.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2457539/2500000), (3672591/2500000), (6121831/2500000)⟩],
    .empty⟩

theorem checked2346 : row2346.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9762679/10000000), (14352361/10000000), (2423713/1000000)⟩],
    .empty⟩

theorem checked2347 : row2347.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9672593/10000000), (2800277/2000000), (23961299/10000000)⟩],
    .empty⟩

theorem checked2348 : row2348.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9590381/10000000), (13666583/10000000), (23685323/10000000)⟩],
    .empty⟩

theorem checked2349 : row2349.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2375281/2500000), (3333419/2500000), (11698577/5000000)⟩],
    .empty⟩

theorem checked2350 : row2350.check Seed.band05.val.rho (Seed.band05.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4616541/5000000), (12989661/10000000), (2271387/1000000)⟩],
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

end Sharp.Step16.Projection
