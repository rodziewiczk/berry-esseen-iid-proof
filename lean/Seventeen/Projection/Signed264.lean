module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12481731/10000000), (789791/400000), (1857869/625000)⟩],
    .empty⟩

theorem checked3696 : row3696.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row3697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(312681/250000), (3849687/2000000), (29525103/10000000)⟩],
    .empty⟩

theorem checked3697 : row3697.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row3698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12542167/10000000), (234673/125000), (14655529/5000000)⟩],
    .empty⟩

theorem checked3698 : row3698.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row3699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12524801/10000000), (9134059/5000000), (29038573/10000000)⟩],
    .empty⟩

theorem checked3699 : row3699.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row3700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6244881/5000000), (17763443/10000000), (14367851/5000000)⟩],
    .empty⟩

theorem checked3700 : row3700.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row3701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1554381/1250000), (17258373/10000000), (28402363/10000000)⟩],
    .empty⟩

theorem checked3701 : row3701.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row3702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1235899/1000000), (2093961/1250000), (876207/312500)⟩],
    .empty⟩

theorem checked3702 : row3702.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row3703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12235961/10000000), (16221519/10000000), (27626867/10000000)⟩],
    .empty⟩

theorem checked3703 : row3703.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row3704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12125301/10000000), (15737039/10000000), (27211699/10000000)⟩],
    .empty⟩

theorem checked3704 : row3704.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row3705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11967773/10000000), (15228653/10000000), (26750601/10000000)⟩],
    .empty⟩

theorem checked3705 : row3705.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row3706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5911597/5000000), (14748043/10000000), (5257609/2000000)⟩],
    .empty⟩

theorem checked3706 : row3706.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row3707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5817109/5000000), (1424561/1000000), (25782877/10000000)⟩],
    .empty⟩

theorem checked3707 : row3707.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row3708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11431143/10000000), (13747357/10000000), (25257749/10000000)⟩],
    .empty⟩

theorem checked3708 : row3708.check Seed.band08.val.rho (Seed.band08.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row3709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5460593/5000000), (6623257/5000000), (24120771/10000000)⟩],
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

end Sharp.Seventeen.Projection
