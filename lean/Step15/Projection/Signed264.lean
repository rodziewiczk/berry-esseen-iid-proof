module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14603351/10000000), (2512381/1250000), (600599/200000)⟩],
    .empty⟩

theorem checked3696 : row3696.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7314051/5000000), (19596743/10000000), (14911209/5000000)⟩],
    .empty⟩

theorem checked3697 : row3697.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14668807/10000000), (19119897/10000000), (29605147/10000000)⟩],
    .empty⟩

theorem checked3698 : row3698.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14643393/10000000), (930363/500000), (14662811/5000000)⟩],
    .empty⟩

theorem checked3699 : row3699.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14599397/10000000), (5791/3200), (29016977/10000000)⟩],
    .empty⟩

theorem checked3700 : row3700.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14533043/10000000), (8793077/5000000), (14339077/5000000)⟩],
    .empty⟩

theorem checked3701 : row3701.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7220513/5000000), (17072813/10000000), (1132333/400000)⟩],
    .empty⟩

theorem checked3702 : row3702.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14290741/10000000), (16531747/10000000), (6971969/2500000)⟩],
    .empty⟩

theorem checked3703 : row3703.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(885049/625000), (16031891/10000000), (3433503/1250000)⟩],
    .empty⟩

theorem checked3704 : row3704.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13971487/10000000), (7757051/5000000), (13499437/5000000)⟩,
     ⟨(1831331/2000000), (412009/400000), (128912/78125)⟩],
    .empty⟩

theorem checked3705 : row3705.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1380293/1000000), (15028187/10000000), (13266043/5000000)⟩,
     ⟨(141483/156250), (9965403/10000000), (16175587/10000000)⟩],
    .empty⟩

theorem checked3706 : row3706.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(212157/156250), (7258253/5000000), (26019421/10000000)⟩,
     ⟨(4468303/5000000), (9631631/10000000), (15817723/10000000)⟩],
    .empty⟩

theorem checked3707 : row3707.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13329499/10000000), (2800663/2000000), (25482143/10000000)⟩,
     ⟨(4403717/5000000), (9305203/10000000), (15443671/10000000)⟩],
    .empty⟩

theorem checked3708 : row3708.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3709 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6367079/5000000), (1686181/1250000), (24337313/10000000)⟩],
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

end Sharp.Step15.Projection
