module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16195301/10000000), (18984103/10000000), (9047813/2500000)⟩],
    .empty⟩

theorem checked3640 : row3640.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4033567/2500000), (18632381/10000000), (4478337/1250000)⟩],
    .empty⟩

theorem checked3641 : row3641.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8030731/5000000), (18265239/10000000), (17724039/5000000)⟩],
    .empty⟩

theorem checked3642 : row3642.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15975081/10000000), (8948349/5000000), (35054587/10000000)⟩],
    .empty⟩

theorem checked3643 : row3643.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15879573/10000000), (1753067/1000000), (1385989/400000)⟩],
    .empty⟩

theorem checked3644 : row3644.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15743129/10000000), (2142409/1250000), (34211863/10000000)⟩],
    .empty⟩

theorem checked3645 : row3645.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1562643/1000000), (2098471/1250000), (33783321/10000000)⟩],
    .empty⟩

theorem checked3646 : row3646.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15497859/10000000), (16436817/10000000), (33342489/10000000)⟩],
    .empty⟩

theorem checked3647 : row3647.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15332389/10000000), (2008061/1250000), (32872447/10000000)⟩],
    .empty⟩

theorem checked3648 : row3648.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7593261/5000000), (3143569/2000000), (1296491/400000)⟩],
    .empty⟩

theorem checked3649 : row3649.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15003699/10000000), (15349717/10000000), (1276933/400000)⟩],
    .empty⟩

theorem checked3650 : row3650.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1484049/1000000), (750343/500000), (7861151/2500000)⟩],
    .empty⟩

theorem checked3651 : row3651.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7262507/5000000), (914897/625000), (30726481/10000000)⟩],
    .empty⟩

theorem checked3652 : row3652.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14021997/10000000), (1426837/1000000), (29655311/10000000)⟩],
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

end Sharp.Seventeen.Projection
