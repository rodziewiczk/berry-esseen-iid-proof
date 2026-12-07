module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19847159/10000000), (757541/400000), (18993801/5000000)⟩],
    .empty⟩

theorem checked3626 : row3626.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(790261/400000), (9322869/5000000), (1504663/400000)⟩],
    .empty⟩

theorem checked3627 : row3627.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9826127/5000000), (9159857/5000000), (37234047/10000000)⟩],
    .empty⟩

theorem checked3628 : row3628.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(609419/312500), (8983197/5000000), (18410279/5000000)⟩],
    .empty⟩

theorem checked3629 : row3629.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9691077/5000000), (8822601/5000000), (18211583/5000000)⟩],
    .empty⟩

theorem checked3630 : row3630.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19253757/10000000), (17325023/10000000), (3601761/1000000)⟩],
    .empty⟩

theorem checked3631 : row3631.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(149323/78125), (17014827/10000000), (8900591/2500000)⟩,
     ⟨(6510523/5000000), (12743969/10000000), (22510433/10000000)⟩],
    .empty⟩

theorem checked3632 : row3632.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9483747/5000000), (16708177/10000000), (17590753/5000000)⟩,
     ⟨(6473897/5000000), (2501969/2000000), (22208297/10000000)⟩],
    .empty⟩

theorem checked3633 : row3633.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18775091/10000000), (8187567/5000000), (34730793/10000000)⟩,
     ⟨(3215131/2500000), (6135431/5000000), (10940843/5000000)⟩],
    .empty⟩

theorem checked3634 : row3634.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1861327/1000000), (16071157/10000000), (34296131/10000000)⟩,
     ⟨(1279841/1000000), (188107/156250), (21615477/10000000)⟩],
    .empty⟩

theorem checked3635 : row3635.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18433347/10000000), (3152223/2000000), (1692437/500000)⟩,
     ⟨(6367817/5000000), (184467/156250), (2669407/1250000)⟩],
    .empty⟩

theorem checked3636 : row3636.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4551159/2500000), (15423151/10000000), (4171317/1250000)⟩,
     ⟨(6330269/5000000), (11569529/10000000), (5268069/2500000)⟩],
    .empty⟩

theorem checked3637 : row3637.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8936631/5000000), (75629/50000), (16337417/5000000)⟩,
     ⟨(12487521/10000000), (11318969/10000000), (20565269/10000000)⟩],
    .empty⟩

theorem checked3638 : row3638.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8666763/5000000), (14793427/10000000), (990299/312500)⟩],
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

end Sharp.Step15.Projection
