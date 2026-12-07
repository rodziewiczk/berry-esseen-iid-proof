module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11430381/10000000), (1720703/1000000), (28513011/10000000)⟩],
    .empty⟩

theorem checked2310 : row2310.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1141061/1000000), (8476437/5000000), (5669319/2000000)⟩],
    .empty⟩

theorem checked2311 : row2311.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(28417/25000), (16631171/10000000), (28154207/10000000)⟩],
    .empty⟩

theorem checked2312 : row2312.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(568029/500000), (8176661/5000000), (5597257/2000000)⟩],
    .empty⟩

theorem checked2313 : row2313.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11321887/10000000), (4012617/2500000), (27786151/10000000)⟩],
    .empty⟩

theorem checked2314 : row2314.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11277091/10000000), (7874303/5000000), (27575539/10000000)⟩],
    .empty⟩

theorem checked2315 : row2315.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2812961/2500000), (15472791/10000000), (27375271/10000000)⟩],
    .empty⟩

theorem checked2316 : row2316.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2794603/2500000), (7580309/5000000), (27131289/10000000)⟩],
    .empty⟩

theorem checked2317 : row2317.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11115621/10000000), (929593/625000), (3361373/1250000)⟩],
    .empty⟩

theorem checked2318 : row2318.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2206399/2000000), (14573387/10000000), (13314709/5000000)⟩],
    .empty⟩

theorem checked2319 : row2319.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2191589/2000000), (7144363/5000000), (3296379/1250000)⟩],
    .empty⟩

theorem checked2320 : row2320.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10878471/10000000), (7002731/5000000), (13052019/5000000)⟩],
    .empty⟩

theorem checked2321 : row2321.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1345739/1250000), (274217/200000), (25786671/10000000)⟩],
    .empty⟩

theorem checked2322 : row2322.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10509003/10000000), (13430757/10000000), (25127717/10000000)⟩],
    .empty⟩

theorem checked2323 : row2323.check Seed.band05.val.rho (Seed.band05.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed165 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2310, checked2310⟩
  | ⟨1, _⟩ => ⟨row2311, checked2311⟩
  | ⟨2, _⟩ => ⟨row2312, checked2312⟩
  | ⟨3, _⟩ => ⟨row2313, checked2313⟩
  | ⟨4, _⟩ => ⟨row2314, checked2314⟩
  | ⟨5, _⟩ => ⟨row2315, checked2315⟩
  | ⟨6, _⟩ => ⟨row2316, checked2316⟩
  | ⟨7, _⟩ => ⟨row2317, checked2317⟩
  | ⟨8, _⟩ => ⟨row2318, checked2318⟩
  | ⟨9, _⟩ => ⟨row2319, checked2319⟩
  | ⟨10, _⟩ => ⟨row2320, checked2320⟩
  | ⟨11, _⟩ => ⟨row2321, checked2321⟩
  | ⟨12, _⟩ => ⟨row2322, checked2322⟩
  | ⟨13, _⟩ => ⟨row2323, checked2323⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
