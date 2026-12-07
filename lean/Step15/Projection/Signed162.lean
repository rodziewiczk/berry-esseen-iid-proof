module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14496659/10000000), (16547963/10000000), (32318147/10000000)⟩],
    .empty⟩

theorem checked2268 : row2268.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row2269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3618967/2500000), (823249/500000), (8038571/2500000)⟩],
    .empty⟩

theorem checked2269 : row2269.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row2270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14404019/10000000), (4063013/2500000), (63903/20000)⟩],
    .empty⟩

theorem checked2270 : row2270.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row2271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2875391/2000000), (16082193/10000000), (6355803/2000000)⟩],
    .empty⟩

theorem checked2271 : row2271.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row2272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7158817/5000000), (15886843/10000000), (3158137/1000000)⟩],
    .empty⟩

theorem checked2272 : row2272.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row2273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14284463/10000000), (7860877/5000000), (31400619/10000000)⟩],
    .empty⟩

theorem checked2273 : row2273.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row2274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1775291/1250000), (3880139/2500000), (31182941/10000000)⟩],
    .empty⟩

theorem checked2274 : row2274.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row2275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14134607/10000000), (3833633/2500000), (30973849/10000000)⟩],
    .empty⟩

theorem checked2275 : row2275.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row2276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14092621/10000000), (1517317/1000000), (7695363/2500000)⟩],
    .empty⟩

theorem checked2276 : row2276.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row2277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1752431/1250000), (14988283/10000000), (30565087/10000000)⟩],
    .empty⟩

theorem checked2277 : row2277.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row2278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2785609/2000000), (14790893/10000000), (15167047/5000000)⟩],
    .empty⟩

theorem checked2278 : row2278.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row2279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6938853/5000000), (14630919/10000000), (602617/200000)⟩],
    .empty⟩

theorem checked2279 : row2279.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row2280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6861111/5000000), (14448089/10000000), (14877741/5000000)⟩],
    .empty⟩

theorem checked2280 : row2280.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row2281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2699059/2000000), (1425403/1000000), (29254909/10000000)⟩],
    .empty⟩

theorem checked2281 : row2281.check Seed.band05.val.rho (Seed.band05.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed162 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2268, checked2268⟩
  | ⟨1, _⟩ => ⟨row2269, checked2269⟩
  | ⟨2, _⟩ => ⟨row2270, checked2270⟩
  | ⟨3, _⟩ => ⟨row2271, checked2271⟩
  | ⟨4, _⟩ => ⟨row2272, checked2272⟩
  | ⟨5, _⟩ => ⟨row2273, checked2273⟩
  | ⟨6, _⟩ => ⟨row2274, checked2274⟩
  | ⟨7, _⟩ => ⟨row2275, checked2275⟩
  | ⟨8, _⟩ => ⟨row2276, checked2276⟩
  | ⟨9, _⟩ => ⟨row2277, checked2277⟩
  | ⟨10, _⟩ => ⟨row2278, checked2278⟩
  | ⟨11, _⟩ => ⟨row2279, checked2279⟩
  | ⟨12, _⟩ => ⟨row2280, checked2280⟩
  | ⟨13, _⟩ => ⟨row2281, checked2281⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
