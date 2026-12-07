module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14954339/10000000), (4773213/2500000), (1569289/500000)⟩],
    .empty⟩

theorem checked3220 : row3220.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14937221/10000000), (4673127/2500000), (31139759/10000000)⟩],
    .empty⟩

theorem checked3221 : row3221.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14905417/10000000), (18277913/10000000), (30872709/10000000)⟩],
    .empty⟩

theorem checked3222 : row3222.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(744769/500000), (17893059/10000000), (30609789/10000000)⟩],
    .empty⟩

theorem checked3223 : row3223.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14831251/10000000), (17476059/10000000), (15150483/5000000)⟩],
    .empty⟩

theorem checked3224 : row3224.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3689049/2500000), (2132797/1250000), (29975877/10000000)⟩],
    .empty⟩

theorem checked3225 : row3225.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7332243/5000000), (3329487/2000000), (5926269/2000000)⟩],
    .empty⟩

theorem checked3226 : row3226.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3227 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14527157/10000000), (202599/125000), (14624469/5000000)⟩],
    .empty⟩

theorem checked3227 : row3227.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1800217/1250000), (7901801/5000000), (28866993/10000000)⟩],
    .empty⟩

theorem checked3228 : row3228.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7138253/5000000), (308249/200000), (28478181/10000000)⟩,
     ⟨(4792487/5000000), (10628281/10000000), (4369677/2500000)⟩],
    .empty⟩

theorem checked3229 : row3229.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7042591/5000000), (14981421/10000000), (28039577/10000000)⟩,
     ⟨(9501137/10000000), (1293987/1250000), (17189061/10000000)⟩],
    .empty⟩

theorem checked3230 : row3230.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3484113/2500000), (7297299/5000000), (27622589/10000000)⟩,
     ⟨(9417587/10000000), (2520563/2500000), (8453323/5000000)⟩],
    .empty⟩

theorem checked3231 : row3231.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6848347/5000000), (110706/78125), (5421531/2000000)⟩,
     ⟨(233087/250000), (4903079/5000000), (129672/78125)⟩],
    .empty⟩

theorem checked3232 : row3232.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3233 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6610453/5000000), (6886947/5000000), (26125479/10000000)⟩],
    .empty⟩

theorem checked3233 : row3233.check Seed.band07.val.rho (Seed.band07.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed230 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3220, checked3220⟩
  | ⟨1, _⟩ => ⟨row3221, checked3221⟩
  | ⟨2, _⟩ => ⟨row3222, checked3222⟩
  | ⟨3, _⟩ => ⟨row3223, checked3223⟩
  | ⟨4, _⟩ => ⟨row3224, checked3224⟩
  | ⟨5, _⟩ => ⟨row3225, checked3225⟩
  | ⟨6, _⟩ => ⟨row3226, checked3226⟩
  | ⟨7, _⟩ => ⟨row3227, checked3227⟩
  | ⟨8, _⟩ => ⟨row3228, checked3228⟩
  | ⟨9, _⟩ => ⟨row3229, checked3229⟩
  | ⟨10, _⟩ => ⟨row3230, checked3230⟩
  | ⟨11, _⟩ => ⟨row3231, checked3231⟩
  | ⟨12, _⟩ => ⟨row3232, checked3232⟩
  | ⟨13, _⟩ => ⟨row3233, checked3233⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
