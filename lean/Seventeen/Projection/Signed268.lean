module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8946047/10000000), (1944361/1000000), (23184317/10000000)⟩],
    .empty⟩

theorem checked3752 : row3752.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1134801/1250000), (9498089/5000000), (1165009/500000)⟩],
    .empty⟩

theorem checked3753 : row3753.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9193443/10000000), (3696489/2000000), (11682437/5000000)⟩],
    .empty⟩

theorem checked3754 : row3754.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9289911/10000000), (17962977/10000000), (4676099/2000000)⟩],
    .empty⟩

theorem checked3755 : row3755.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4683433/5000000), (17438769/10000000), (23349149/10000000)⟩],
    .empty⟩

theorem checked3756 : row3756.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4711813/5000000), (16910803/10000000), (23272933/10000000)⟩],
    .empty⟩

theorem checked3757 : row3757.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9430387/10000000), (8176241/5000000), (722821/312500)⟩],
    .empty⟩

theorem checked3758 : row3758.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4722833/5000000), (15819949/10000000), (22970713/10000000)⟩],
    .empty⟩

theorem checked3759 : row3759.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(117637/125000), (15260567/10000000), (11374639/5000000)⟩],
    .empty⟩

theorem checked3760 : row3760.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4676867/5000000), (1471763/1000000), (11244899/5000000)⟩],
    .empty⟩

theorem checked3761 : row3761.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1855697/2000000), (2835533/2000000), (22197323/10000000)⟩],
    .empty⟩

theorem checked3762 : row3762.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(144077/156250), (6844197/5000000), (5478621/2500000)⟩],
    .empty⟩

theorem checked3763 : row3763.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9203139/10000000), (1333337/1000000), (21912999/10000000)⟩],
    .empty⟩

theorem checked3764 : row3764.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9039521/10000000), (1623693/1250000), (10781567/5000000)⟩],
    .empty⟩

theorem checked3765 : row3765.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed268 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3752, checked3752⟩
  | ⟨1, _⟩ => ⟨row3753, checked3753⟩
  | ⟨2, _⟩ => ⟨row3754, checked3754⟩
  | ⟨3, _⟩ => ⟨row3755, checked3755⟩
  | ⟨4, _⟩ => ⟨row3756, checked3756⟩
  | ⟨5, _⟩ => ⟨row3757, checked3757⟩
  | ⟨6, _⟩ => ⟨row3758, checked3758⟩
  | ⟨7, _⟩ => ⟨row3759, checked3759⟩
  | ⟨8, _⟩ => ⟨row3760, checked3760⟩
  | ⟨9, _⟩ => ⟨row3761, checked3761⟩
  | ⟨10, _⟩ => ⟨row3762, checked3762⟩
  | ⟨11, _⟩ => ⟨row3763, checked3763⟩
  | ⟨12, _⟩ => ⟨row3764, checked3764⟩
  | ⟨13, _⟩ => ⟨row3765, checked3765⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
