module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1934851/1250000), (19743231/10000000), (33202419/10000000)⟩],
    .empty⟩

theorem checked3668 : row3668.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7726951/5000000), (9643743/5000000), (32888021/10000000)⟩],
    .empty⟩

theorem checked3669 : row3669.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7703931/5000000), (1176799/625000), (32547191/10000000)⟩],
    .empty⟩

theorem checked3670 : row3670.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3836779/2500000), (18372703/10000000), (8046327/2500000)⟩],
    .empty⟩

theorem checked3671 : row3671.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15268967/10000000), (8958547/5000000), (7950361/2500000)⟩],
    .empty⟩

theorem checked3672 : row3672.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15171063/10000000), (17460081/10000000), (31394861/10000000)⟩],
    .empty⟩

theorem checked3673 : row3673.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7512287/5000000), (16977917/10000000), (30947179/10000000)⟩],
    .empty⟩

theorem checked3674 : row3674.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3724331/2500000), (16532379/10000000), (30504151/10000000)⟩],
    .empty⟩

theorem checked3675 : row3675.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2944177/2000000), (16072047/10000000), (6004191/2000000)⟩],
    .empty⟩

theorem checked3676 : row3676.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1456389/1000000), (3910189/2500000), (14771751/5000000)⟩],
    .empty⟩

theorem checked3677 : row3677.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7180023/5000000), (7592997/5000000), (7257111/2500000)⟩],
    .empty⟩

theorem checked3678 : row3678.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14142971/10000000), (14734179/10000000), (5699671/2000000)⟩],
    .empty⟩

theorem checked3679 : row3679.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(216409/156250), (7137991/5000000), (27853199/10000000)⟩],
    .empty⟩

theorem checked3680 : row3680.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13294549/10000000), (13838081/10000000), (26698283/10000000)⟩],
    .empty⟩

theorem checked3681 : row3681.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed262 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3668, checked3668⟩
  | ⟨1, _⟩ => ⟨row3669, checked3669⟩
  | ⟨2, _⟩ => ⟨row3670, checked3670⟩
  | ⟨3, _⟩ => ⟨row3671, checked3671⟩
  | ⟨4, _⟩ => ⟨row3672, checked3672⟩
  | ⟨5, _⟩ => ⟨row3673, checked3673⟩
  | ⟨6, _⟩ => ⟨row3674, checked3674⟩
  | ⟨7, _⟩ => ⟨row3675, checked3675⟩
  | ⟨8, _⟩ => ⟨row3676, checked3676⟩
  | ⟨9, _⟩ => ⟨row3677, checked3677⟩
  | ⟨10, _⟩ => ⟨row3678, checked3678⟩
  | ⟨11, _⟩ => ⟨row3679, checked3679⟩
  | ⟨12, _⟩ => ⟨row3680, checked3680⟩
  | ⟨13, _⟩ => ⟨row3681, checked3681⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
