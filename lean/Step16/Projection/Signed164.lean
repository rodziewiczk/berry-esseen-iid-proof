module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6048021/5000000), (16968389/10000000), (29745539/10000000)⟩],
    .empty⟩

theorem checked2296 : row2296.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2409987/2000000), (1046271/625000), (5910599/2000000)⟩],
    .empty⟩

theorem checked2297 : row2297.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(751027/625000), (8235859/5000000), (29365851/10000000)⟩],
    .empty⟩

theorem checked2298 : row2298.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12003627/10000000), (16228877/10000000), (14595307/5000000)⟩],
    .empty⟩

theorem checked2299 : row2299.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11959713/10000000), (3192271/2000000), (28986169/10000000)⟩],
    .empty⟩

theorem checked2300 : row2300.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11894359/10000000), (7839353/5000000), (575211/200000)⟩],
    .empty⟩

theorem checked2301 : row2301.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11865869/10000000), (964859/625000), (28560077/10000000)⟩],
    .empty⟩

theorem checked2302 : row2302.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5903491/5000000), (3795713/2500000), (28331693/10000000)⟩],
    .empty⟩

theorem checked2303 : row2303.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5864107/5000000), (1864347/1250000), (28083957/10000000)⟩],
    .empty⟩

theorem checked2304 : row2304.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(582997/500000), (14661669/10000000), (27840923/10000000)⟩],
    .empty⟩

theorem checked2305 : row2305.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1451467/1250000), (7216133/5000000), (1380509/500000)⟩],
    .empty⟩

theorem checked2306 : row2306.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11534253/10000000), (2836199/2000000), (13676573/5000000)⟩],
    .empty⟩

theorem checked2307 : row2307.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2851209/2500000), (13918191/10000000), (27004793/10000000)⟩],
    .empty⟩

theorem checked2308 : row2308.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11162913/10000000), (13669379/10000000), (26389813/10000000)⟩],
    .empty⟩

theorem checked2309 : row2309.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed164 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2296, checked2296⟩
  | ⟨1, _⟩ => ⟨row2297, checked2297⟩
  | ⟨2, _⟩ => ⟨row2298, checked2298⟩
  | ⟨3, _⟩ => ⟨row2299, checked2299⟩
  | ⟨4, _⟩ => ⟨row2300, checked2300⟩
  | ⟨5, _⟩ => ⟨row2301, checked2301⟩
  | ⟨6, _⟩ => ⟨row2302, checked2302⟩
  | ⟨7, _⟩ => ⟨row2303, checked2303⟩
  | ⟨8, _⟩ => ⟨row2304, checked2304⟩
  | ⟨9, _⟩ => ⟨row2305, checked2305⟩
  | ⟨10, _⟩ => ⟨row2306, checked2306⟩
  | ⟨11, _⟩ => ⟨row2307, checked2307⟩
  | ⟨12, _⟩ => ⟨row2308, checked2308⟩
  | ⟨13, _⟩ => ⟨row2309, checked2309⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
