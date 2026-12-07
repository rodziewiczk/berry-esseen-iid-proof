module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(663897/625000), (2477287/1250000), (6248467/2500000)⟩],
    .empty⟩

theorem checked3738 : row3738.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5375677/5000000), (4834921/2500000), (5007701/2000000)⟩],
    .empty⟩

theorem checked3739 : row3739.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5430147/5000000), (18823593/10000000), (25035097/10000000)⟩],
    .empty⟩

theorem checked3740 : row3740.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2737059/2500000), (2287883/1250000), (12492903/5000000)⟩],
    .empty⟩

theorem checked3741 : row3741.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10977707/10000000), (17747197/10000000), (24865311/10000000)⟩],
    .empty⟩

theorem checked3742 : row3742.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11021881/10000000), (17220619/10000000), (6182731/2500000)⟩],
    .empty⟩

theorem checked3743 : row3743.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1101029/1000000), (4165867/2500000), (4906483/2000000)⟩],
    .empty⟩

theorem checked3744 : row3744.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5488333/5000000), (8052889/5000000), (12148409/5000000)⟩],
    .empty⟩

theorem checked3745 : row3745.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10918403/10000000), (15546013/10000000), (187687/78125)⟩],
    .empty⟩

theorem checked3746 : row3746.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(677589/625000), (15008909/10000000), (11859777/5000000)⟩],
    .empty⟩

theorem checked3747 : row3747.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5370459/5000000), (7235557/5000000), (1169077/500000)⟩],
    .empty⟩

theorem checked3748 : row3748.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5311301/5000000), (13937679/10000000), (23015167/10000000)⟩],
    .empty⟩

theorem checked3749 : row3749.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3750 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10469453/10000000), (3350707/2500000), (22610133/10000000)⟩],
    .empty⟩

theorem checked3750 : row3750.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3751 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1276183/1250000), (3252933/2500000), (1380697/625000)⟩],
    .empty⟩

theorem checked3751 : row3751.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed267 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3738, checked3738⟩
  | ⟨1, _⟩ => ⟨row3739, checked3739⟩
  | ⟨2, _⟩ => ⟨row3740, checked3740⟩
  | ⟨3, _⟩ => ⟨row3741, checked3741⟩
  | ⟨4, _⟩ => ⟨row3742, checked3742⟩
  | ⟨5, _⟩ => ⟨row3743, checked3743⟩
  | ⟨6, _⟩ => ⟨row3744, checked3744⟩
  | ⟨7, _⟩ => ⟨row3745, checked3745⟩
  | ⟨8, _⟩ => ⟨row3746, checked3746⟩
  | ⟨9, _⟩ => ⟨row3747, checked3747⟩
  | ⟨10, _⟩ => ⟨row3748, checked3748⟩
  | ⟨11, _⟩ => ⟨row3749, checked3749⟩
  | ⟨12, _⟩ => ⟨row3750, checked3750⟩
  | ⟨13, _⟩ => ⟨row3751, checked3751⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
