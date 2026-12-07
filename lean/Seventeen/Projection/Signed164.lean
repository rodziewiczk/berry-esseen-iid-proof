module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11248681/10000000), (8418511/5000000), (14814443/5000000)⟩],
    .empty⟩

theorem checked2296 : row2296.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1400531/1250000), (664607/400000), (5886217/2000000)⟩],
    .empty⟩

theorem checked2297 : row2297.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11170813/10000000), (8174293/5000000), (1461889/500000)⟩],
    .empty⟩

theorem checked2298 : row2298.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5577513/5000000), (1610623/1000000), (2905471/1000000)⟩],
    .empty⟩

theorem checked2299 : row2299.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2777861/2500000), (15840701/10000000), (28843349/10000000)⟩],
    .empty⟩

theorem checked2300 : row2300.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5524109/5000000), (15560627/10000000), (28610963/10000000)⟩],
    .empty⟩

theorem checked2301 : row2301.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1377153/1250000), (15324699/10000000), (28401631/10000000)⟩],
    .empty⟩

theorem checked2302 : row2302.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5479549/5000000), (1883957/1250000), (14082649/5000000)⟩],
    .empty⟩

theorem checked2303 : row2303.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5441431/5000000), (7403017/5000000), (27909831/10000000)⟩],
    .empty⟩

theorem checked2304 : row2304.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5407823/5000000), (1455473/1000000), (27658221/10000000)⟩],
    .empty⟩

theorem checked2305 : row2305.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(671503/625000), (14304411/10000000), (5479863/2000000)⟩],
    .empty⟩

theorem checked2306 : row2306.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10655913/10000000), (2808613/2000000), (3390381/1250000)⟩],
    .empty⟩

theorem checked2307 : row2307.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5270873/5000000), (862187/625000), (13385023/5000000)⟩],
    .empty⟩

theorem checked2308 : row2308.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10300527/10000000), (846081/625000), (26133943/10000000)⟩],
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

end Sharp.Seventeen.Projection
