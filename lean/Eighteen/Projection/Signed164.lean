module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2296 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10519667/10000000), (8365171/5000000), (29538603/10000000)⟩],
    .empty⟩

theorem checked2296 : row2296.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2297 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10479447/10000000), (2063859/1250000), (29342849/10000000)⟩],
    .empty⟩

theorem checked2297 : row2297.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1306129/1250000), (16246091/10000000), (29151087/10000000)⟩],
    .empty⟩

theorem checked2298 : row2298.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1043397/1000000), (640169/400000), (28968423/10000000)⟩],
    .empty⟩

theorem checked2299 : row2299.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10393973/10000000), (7870243/5000000), (28758543/10000000)⟩],
    .empty⟩

theorem checked2300 : row2300.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1292003/1250000), (15462757/10000000), (14264047/5000000)⟩],
    .empty⟩

theorem checked2301 : row2301.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2576657/2500000), (1523113/1000000), (14159553/5000000)⟩],
    .empty⟩

theorem checked2302 : row2302.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5126447/5000000), (14979771/10000000), (7021041/2500000)⟩],
    .empty⟩

theorem checked2303 : row2303.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2036537/2000000), (2943281/2000000), (27830573/10000000)⟩],
    .empty⟩

theorem checked2304 : row2304.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10120359/10000000), (14466757/10000000), (2758029/1000000)⟩],
    .empty⟩

theorem checked2305 : row2305.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1005389/1000000), (14218081/10000000), (27322681/10000000)⟩],
    .empty⟩

theorem checked2306 : row2306.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9972453/10000000), (697949/500000), (27048221/10000000)⟩],
    .empty⟩

theorem checked2307 : row2307.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(394633/400000), (6856263/5000000), (6674089/2500000)⟩],
    .empty⟩

theorem checked2308 : row2308.check Seed.band05.val.rho (Seed.band05.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9640029/10000000), (1345707/1000000), (13030787/5000000)⟩],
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

end Sharp.Eighteen.Projection
