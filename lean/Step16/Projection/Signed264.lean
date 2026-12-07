module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2691351/2000000), (3981323/2000000), (7466159/2500000)⟩],
    .empty⟩

theorem checked3696 : row3696.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13482071/10000000), (19407519/10000000), (14830367/5000000)⟩],
    .empty⟩

theorem checked3697 : row3697.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1351967/1000000), (18931897/10000000), (920163/312500)⟩],
    .empty⟩

theorem checked3698 : row3698.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13498773/10000000), (1151437/625000), (14584749/5000000)⟩],
    .empty⟩

theorem checked3699 : row3699.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13459701/10000000), (4478919/2500000), (14431983/5000000)⟩],
    .empty⟩

theorem checked3700 : row3700.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13399697/10000000), (17407991/10000000), (14264049/5000000)⟩],
    .empty⟩

theorem checked3701 : row3701.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13316403/10000000), (16898241/10000000), (28161563/10000000)⟩],
    .empty⟩

theorem checked3702 : row3702.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1647629/1250000), (8181259/5000000), (13872901/5000000)⟩],
    .empty⟩

theorem checked3703 : row3703.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26123/20000), (396787/250000), (27328471/10000000)⟩],
    .empty⟩

theorem checked3704 : row3704.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1288951/1000000), (12287/8000), (26863663/10000000)⟩],
    .empty⟩

theorem checked3705 : row3705.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1273387/1000000), (7437841/5000000), (26399151/10000000)⟩],
    .empty⟩

theorem checked3706 : row3706.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12528491/10000000), (7184489/5000000), (809079/312500)⟩],
    .empty⟩

theorem checked3707 : row3707.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6153617/5000000), (13865749/10000000), (12680719/5000000)⟩],
    .empty⟩

theorem checked3708 : row3708.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(293879/250000), (6678331/5000000), (24218929/10000000)⟩],
    .empty⟩

theorem checked3709 : row3709.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed264 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3696, checked3696⟩
  | ⟨1, _⟩ => ⟨row3697, checked3697⟩
  | ⟨2, _⟩ => ⟨row3698, checked3698⟩
  | ⟨3, _⟩ => ⟨row3699, checked3699⟩
  | ⟨4, _⟩ => ⟨row3700, checked3700⟩
  | ⟨5, _⟩ => ⟨row3701, checked3701⟩
  | ⟨6, _⟩ => ⟨row3702, checked3702⟩
  | ⟨7, _⟩ => ⟨row3703, checked3703⟩
  | ⟨8, _⟩ => ⟨row3704, checked3704⟩
  | ⟨9, _⟩ => ⟨row3705, checked3705⟩
  | ⟨10, _⟩ => ⟨row3706, checked3706⟩
  | ⟨11, _⟩ => ⟨row3707, checked3707⟩
  | ⟨12, _⟩ => ⟨row3708, checked3708⟩
  | ⟨13, _⟩ => ⟨row3709, checked3709⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
