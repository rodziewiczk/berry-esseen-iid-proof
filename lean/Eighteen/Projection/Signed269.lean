module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7523137/10000000), (9524747/5000000), (21419589/10000000)⟩],
    .empty⟩

theorem checked3766 : row3766.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7654617/10000000), (145653/78125), (21603251/10000000)⟩],
    .empty⟩

theorem checked3767 : row3767.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1949437/2500000), (2270353/1250000), (10879069/5000000)⟩],
    .empty⟩

theorem checked3768 : row3768.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3949493/5000000), (3529667/2000000), (21836807/10000000)⟩],
    .empty⟩

theorem checked3769 : row3769.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7983127/10000000), (1712787/1000000), (21866151/10000000)⟩],
    .empty⟩

theorem checked3770 : row3770.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8049243/10000000), (16602469/10000000), (10924089/5000000)⟩],
    .empty⟩

theorem checked3771 : row3771.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8070661/10000000), (16046651/10000000), (1088093/500000)⟩],
    .empty⟩

theorem checked3772 : row3772.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8098967/10000000), (1551447/1000000), (21655551/10000000)⟩],
    .empty⟩

theorem checked3773 : row3773.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4053973/5000000), (468209/312500), (21507891/10000000)⟩],
    .empty⟩

theorem checked3774 : row3774.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8071827/10000000), (14443919/10000000), (21298669/10000000)⟩],
    .empty⟩

theorem checked3775 : row3775.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4037079/5000000), (13995913/10000000), (10584243/5000000)⟩],
    .empty⟩

theorem checked3776 : row3776.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1623207/2000000), (13675121/10000000), (10630901/5000000)⟩],
    .empty⟩

theorem checked3777 : row3777.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3778 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8138063/10000000), (3334387/2500000), (426227/200000)⟩],
    .empty⟩

theorem checked3778 : row3778.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3779 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7995133/10000000), (648121/500000), (21011847/10000000)⟩],
    .empty⟩

theorem checked3779 : row3779.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed269 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3766, checked3766⟩
  | ⟨1, _⟩ => ⟨row3767, checked3767⟩
  | ⟨2, _⟩ => ⟨row3768, checked3768⟩
  | ⟨3, _⟩ => ⟨row3769, checked3769⟩
  | ⟨4, _⟩ => ⟨row3770, checked3770⟩
  | ⟨5, _⟩ => ⟨row3771, checked3771⟩
  | ⟨6, _⟩ => ⟨row3772, checked3772⟩
  | ⟨7, _⟩ => ⟨row3773, checked3773⟩
  | ⟨8, _⟩ => ⟨row3774, checked3774⟩
  | ⟨9, _⟩ => ⟨row3775, checked3775⟩
  | ⟨10, _⟩ => ⟨row3776, checked3776⟩
  | ⟨11, _⟩ => ⟨row3777, checked3777⟩
  | ⟨12, _⟩ => ⟨row3778, checked3778⟩
  | ⟨13, _⟩ => ⟨row3779, checked3779⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
