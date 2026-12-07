module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1600911/1000000), (18482491/10000000), (18806437/5000000)⟩],
    .empty⟩

theorem checked3626 : row3626.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15933069/10000000), (9100831/5000000), (1861887/500000)⟩],
    .empty⟩

theorem checked3627 : row3627.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3955401/2500000), (8930449/5000000), (36833053/10000000)⟩],
    .empty⟩

theorem checked3628 : row3628.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15727621/10000000), (3509001/2000000), (18218913/5000000)⟩],
    .empty⟩

theorem checked3629 : row3629.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15626983/10000000), (8617183/5000000), (56304/15625)⟩],
    .empty⟩

theorem checked3630 : row3630.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7759273/5000000), (16932889/10000000), (1113207/312500)⟩],
    .empty⟩

theorem checked3631 : row3631.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15401321/10000000), (831553/500000), (35201491/10000000)⟩],
    .empty⟩

theorem checked3632 : row3632.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15252771/10000000), (16308879/10000000), (34755019/10000000)⟩],
    .empty⟩

theorem checked3633 : row3633.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15122689/10000000), (4002591/2500000), (34319431/10000000)⟩],
    .empty⟩

theorem checked3634 : row3634.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7492937/5000000), (1964129/1250000), (2117287/625000)⟩],
    .empty⟩

theorem checked3635 : row3635.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7409117/5000000), (3848929/2500000), (33409219/10000000)⟩],
    .empty⟩

theorem checked3636 : row3636.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7332537/5000000), (15098001/10000000), (8237541/2500000)⟩],
    .empty⟩

theorem checked3637 : row3637.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14359017/10000000), (14788201/10000000), (32213747/10000000)⟩],
    .empty⟩

theorem checked3638 : row3638.check Seed.band08.val.rho (Seed.band08.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(870949/625000), (2897167/2000000), (975949/312500)⟩],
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

end Sharp.Eighteen.Projection
