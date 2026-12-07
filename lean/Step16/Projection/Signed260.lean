module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(543829/312500), (9568189/5000000), (18157347/5000000)⟩],
    .empty⟩

theorem checked3640 : row3640.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17336029/10000000), (18781967/10000000), (7189607/2000000)⟩],
    .empty⟩

theorem checked3641 : row3641.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3451403/2000000), (9206087/5000000), (7113477/2000000)⟩],
    .empty⟩

theorem checked3642 : row3642.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17162987/10000000), (4510137/2500000), (35171559/10000000)⟩],
    .empty⟩

theorem checked3643 : row3643.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17059831/10000000), (17671927/10000000), (34764797/10000000)⟩],
    .empty⟩

theorem checked3644 : row3644.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16910469/10000000), (4318991/2500000), (34323457/10000000)⟩],
    .empty⟩

theorem checked3645 : row3645.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8392393/5000000), (16917061/10000000), (8473287/2500000)⟩],
    .empty⟩

theorem checked3646 : row3646.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8322981/5000000), (8281663/5000000), (16725139/5000000)⟩],
    .empty⟩

theorem checked3647 : row3647.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8232939/5000000), (16186813/10000000), (4122129/1250000)⟩],
    .empty⟩

theorem checked3648 : row3648.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(407729/250000), (7918911/5000000), (16257627/5000000)⟩],
    .empty⟩

theorem checked3649 : row3649.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4027441/2500000), (154649/100000), (16011327/5000000)⟩],
    .empty⟩

theorem checked3650 : row3650.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1593553/1000000), (15120463/10000000), (15771513/5000000)⟩],
    .empty⟩

theorem checked3651 : row3651.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3897497/2500000), (921463/625000), (963077/312500)⟩],
    .empty⟩

theorem checked3652 : row3652.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7525411/5000000), (7184761/5000000), (14872617/5000000)⟩],
    .empty⟩

theorem checked3653 : row3653.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed260 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3640, checked3640⟩
  | ⟨1, _⟩ => ⟨row3641, checked3641⟩
  | ⟨2, _⟩ => ⟨row3642, checked3642⟩
  | ⟨3, _⟩ => ⟨row3643, checked3643⟩
  | ⟨4, _⟩ => ⟨row3644, checked3644⟩
  | ⟨5, _⟩ => ⟨row3645, checked3645⟩
  | ⟨6, _⟩ => ⟨row3646, checked3646⟩
  | ⟨7, _⟩ => ⟨row3647, checked3647⟩
  | ⟨8, _⟩ => ⟨row3648, checked3648⟩
  | ⟨9, _⟩ => ⟨row3649, checked3649⟩
  | ⟨10, _⟩ => ⟨row3650, checked3650⟩
  | ⟨11, _⟩ => ⟨row3651, checked3651⟩
  | ⟨12, _⟩ => ⟨row3652, checked3652⟩
  | ⟨13, _⟩ => ⟨row3653, checked3653⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
