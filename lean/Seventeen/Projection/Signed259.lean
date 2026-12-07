module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17104553/10000000), (29773/16000), (9428459/2500000)⟩],
    .empty⟩

theorem checked3626 : row3626.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2127839/1250000), (18325063/10000000), (291696/78125)⟩],
    .empty⟩

theorem checked3627 : row3627.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16901151/10000000), (3596063/2000000), (18464697/5000000)⟩],
    .empty⟩

theorem checked3628 : row3628.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16799917/10000000), (17661911/10000000), (36532383/10000000)⟩],
    .empty⟩

theorem checked3629 : row3629.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16692033/10000000), (17345957/10000000), (1128989/312500)⟩],
    .empty⟩

theorem checked3630 : row3630.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16575883/10000000), (852069/500000), (35714279/10000000)⟩],
    .empty⟩

theorem checked3631 : row3631.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3290009/2000000), (16737239/10000000), (17645749/5000000)⟩],
    .empty⟩

theorem checked3632 : row3632.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16289387/10000000), (8205763/5000000), (8710591/2500000)⟩],
    .empty⟩

theorem checked3633 : row3633.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16150303/10000000), (8055527/5000000), (34405457/10000000)⟩],
    .empty⟩

theorem checked3634 : row3634.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16004077/10000000), (790589/500000), (33961329/10000000)⟩],
    .empty⟩

theorem checked3635 : row3635.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7911639/5000000), (7745537/5000000), (6698291/2000000)⟩],
    .empty⟩

theorem checked3636 : row3636.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1565407/1000000), (7593421/5000000), (33027333/10000000)⟩],
    .empty⟩

theorem checked3637 : row3637.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3831903/2500000), (7437289/5000000), (3228951/1000000)⟩],
    .empty⟩

theorem checked3638 : row3638.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(743803/500000), (582783/400000), (31304873/10000000)⟩],
    .empty⟩

theorem checked3639 : row3639.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed259 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3626, checked3626⟩
  | ⟨1, _⟩ => ⟨row3627, checked3627⟩
  | ⟨2, _⟩ => ⟨row3628, checked3628⟩
  | ⟨3, _⟩ => ⟨row3629, checked3629⟩
  | ⟨4, _⟩ => ⟨row3630, checked3630⟩
  | ⟨5, _⟩ => ⟨row3631, checked3631⟩
  | ⟨6, _⟩ => ⟨row3632, checked3632⟩
  | ⟨7, _⟩ => ⟨row3633, checked3633⟩
  | ⟨8, _⟩ => ⟨row3634, checked3634⟩
  | ⟨9, _⟩ => ⟨row3635, checked3635⟩
  | ⟨10, _⟩ => ⟨row3636, checked3636⟩
  | ⟨11, _⟩ => ⟨row3637, checked3637⟩
  | ⟨12, _⟩ => ⟨row3638, checked3638⟩
  | ⟨13, _⟩ => ⟨row3639, checked3639⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
