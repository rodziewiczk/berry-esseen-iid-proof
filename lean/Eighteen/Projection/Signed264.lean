module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11642629/10000000), (19607683/10000000), (29608591/10000000)⟩],
    .empty⟩

theorem checked3696 : row3696.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(145851/125000), (19113729/10000000), (14705227/5000000)⟩],
    .empty⟩

theorem checked3697 : row3697.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11700683/10000000), (9320001/5000000), (29197659/10000000)⟩],
    .empty⟩

theorem checked3698 : row3698.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11686109/10000000), (1813701/1000000), (7231983/2500000)⟩],
    .empty⟩

theorem checked3699 : row3699.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5827209/5000000), (8817313/5000000), (28627353/10000000)⟩],
    .empty⟩

theorem checked3700 : row3700.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2901041/2500000), (8565911/5000000), (14148097/5000000)⟩],
    .empty⟩

theorem checked3701 : row3701.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11534187/10000000), (2078471/1250000), (13967421/5000000)⟩],
    .empty⟩

theorem checked3702 : row3702.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5710753/5000000), (16105879/10000000), (215051/78125)⟩],
    .empty⟩

theorem checked3703 : row3703.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11318483/10000000), (15623541/10000000), (6778307/2500000)⟩],
    .empty⟩

theorem checked3704 : row3704.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11173191/10000000), (15118909/10000000), (666383/250000)⟩],
    .empty⟩

theorem checked3705 : row3705.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2759547/2500000), (915027/625000), (13097229/5000000)⟩],
    .empty⟩

theorem checked3706 : row3706.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5431589/5000000), (1414169/1000000), (25692263/10000000)⟩],
    .empty⟩

theorem checked3707 : row3707.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10674819/10000000), (13647079/10000000), (3146249/1250000)⟩],
    .empty⟩

theorem checked3708 : row3708.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2550531/2500000), (13154429/10000000), (24038711/10000000)⟩],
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

end Sharp.Eighteen.Projection
