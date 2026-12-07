module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3262451/5000000), (1845263/1000000), (15852189/10000000)⟩],
    .empty⟩

theorem checked3374 : row3374.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(81587/125000), (18273007/10000000), (8092599/5000000)⟩],
    .empty⟩

theorem checked3375 : row3375.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6449493/10000000), (3572069/2000000), (1647983/1000000)⟩],
    .empty⟩

theorem checked3376 : row3376.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6366333/10000000), (2179901/1250000), (1045817/625000)⟩],
    .empty⟩

theorem checked3377 : row3377.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6251889/10000000), (1061551/625000), (3383959/2000000)⟩],
    .empty⟩

theorem checked3378 : row3378.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3158509/5000000), (8289329/5000000), (8555897/5000000)⟩],
    .empty⟩

theorem checked3379 : row3379.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6467373/10000000), (16335547/10000000), (349107/200000)⟩],
    .empty⟩

theorem checked3380 : row3380.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6644551/10000000), (1615321/1000000), (3570391/2000000)⟩],
    .empty⟩

theorem checked3381 : row3381.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3392383/5000000), (15924449/10000000), (18188801/10000000)⟩],
    .empty⟩

theorem checked3382 : row3382.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3457373/5000000), (15677193/10000000), (18491533/10000000)⟩],
    .empty⟩

theorem checked3383 : row3383.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1758353/2500000), (3853047/2500000), (1172469/625000)⟩,
     ⟨(1035267/2500000), (4059737/5000000), (5221957/5000000)⟩],
    .empty⟩

theorem checked3384 : row3384.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(892479/1250000), (15130251/10000000), (296753/156250)⟩,
     ⟨(4163559/10000000), (494109/625000), (10400419/10000000)⟩],
    .empty⟩

theorem checked3385 : row3385.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7233217/10000000), (14832273/10000000), (3837837/2000000)⟩,
     ⟨(4178157/10000000), (960967/1250000), (2582819/2500000)⟩],
    .empty⟩

theorem checked3386 : row3386.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3387 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7239341/10000000), (14491063/10000000), (600287/312500)⟩],
    .empty⟩

theorem checked3387 : row3387.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed241 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3374, checked3374⟩
  | ⟨1, _⟩ => ⟨row3375, checked3375⟩
  | ⟨2, _⟩ => ⟨row3376, checked3376⟩
  | ⟨3, _⟩ => ⟨row3377, checked3377⟩
  | ⟨4, _⟩ => ⟨row3378, checked3378⟩
  | ⟨5, _⟩ => ⟨row3379, checked3379⟩
  | ⟨6, _⟩ => ⟨row3380, checked3380⟩
  | ⟨7, _⟩ => ⟨row3381, checked3381⟩
  | ⟨8, _⟩ => ⟨row3382, checked3382⟩
  | ⟨9, _⟩ => ⟨row3383, checked3383⟩
  | ⟨10, _⟩ => ⟨row3384, checked3384⟩
  | ⟨11, _⟩ => ⟨row3385, checked3385⟩
  | ⟨12, _⟩ => ⟨row3386, checked3386⟩
  | ⟨13, _⟩ => ⟨row3387, checked3387⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
