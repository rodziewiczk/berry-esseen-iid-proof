module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(251807/312500), (17505227/10000000), (2084337/1000000)⟩],
    .empty⟩

theorem checked2394 : row2394.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(812103/1000000), (17198849/10000000), (2611033/1250000)⟩],
    .empty⟩

theorem checked2395 : row2395.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(510957/625000), (672627/400000), (2613343/1250000)⟩],
    .empty⟩

theorem checked2396 : row2396.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2047407/2500000), (16401317/10000000), (10436449/5000000)⟩],
    .empty⟩

theorem checked2397 : row2397.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8224873/10000000), (8007631/5000000), (20841097/10000000)⟩],
    .empty⟩

theorem checked2398 : row2398.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2062543/2500000), (15628301/10000000), (10392587/5000000)⟩],
    .empty⟩

theorem checked2399 : row2399.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2400 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4107613/5000000), (3798087/2500000), (20663257/10000000)⟩],
    .empty⟩

theorem checked2400 : row2400.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2401 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4110079/5000000), (2960937/2000000), (20561733/10000000)⟩],
    .empty⟩

theorem checked2401 : row2401.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4092383/5000000), (3597021/2500000), (20413099/10000000)⟩],
    .empty⟩

theorem checked2402 : row2402.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8169141/10000000), (7000589/5000000), (10134417/5000000)⟩],
    .empty⟩

theorem checked2403 : row2403.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8113571/10000000), (1700189/1250000), (20079419/10000000)⟩,
     ⟨(158561/312500), (8082077/10000000), (11683903/10000000)⟩],
    .empty⟩

theorem checked2404 : row2404.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8029781/10000000), (13185801/10000000), (3971089/2000000)⟩,
     ⟨(2513493/5000000), (1567819/2000000), (576743/500000)⟩],
    .empty⟩

theorem checked2405 : row2405.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2406 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7954827/10000000), (12788833/10000000), (19628373/10000000)⟩],
    .empty⟩

theorem checked2406 : row2406.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2407 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(121129/156250), (309633/250000), (3824617/2000000)⟩],
    .empty⟩

theorem checked2407 : row2407.check Seed.band05.val.rho (Seed.band05.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed171 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2394, checked2394⟩
  | ⟨1, _⟩ => ⟨row2395, checked2395⟩
  | ⟨2, _⟩ => ⟨row2396, checked2396⟩
  | ⟨3, _⟩ => ⟨row2397, checked2397⟩
  | ⟨4, _⟩ => ⟨row2398, checked2398⟩
  | ⟨5, _⟩ => ⟨row2399, checked2399⟩
  | ⟨6, _⟩ => ⟨row2400, checked2400⟩
  | ⟨7, _⟩ => ⟨row2401, checked2401⟩
  | ⟨8, _⟩ => ⟨row2402, checked2402⟩
  | ⟨9, _⟩ => ⟨row2403, checked2403⟩
  | ⟨10, _⟩ => ⟨row2404, checked2404⟩
  | ⟨11, _⟩ => ⟨row2405, checked2405⟩
  | ⟨12, _⟩ => ⟨row2406, checked2406⟩
  | ⟨13, _⟩ => ⟨row2407, checked2407⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
