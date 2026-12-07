module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18692149/10000000), (17463917/10000000), (40410009/10000000)⟩],
    .empty⟩

theorem checked3598 : row3598.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9317797/5000000), (17379029/10000000), (8027281/2000000)⟩],
    .empty⟩

theorem checked3599 : row3599.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(927313/500000), (8596251/5000000), (19919987/5000000)⟩],
    .empty⟩

theorem checked3600 : row3600.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9227769/5000000), (17007731/10000000), (39541911/10000000)⟩],
    .empty⟩

theorem checked3601 : row3601.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9180141/5000000), (52569/31250), (4905017/1250000)⟩],
    .empty⟩

theorem checked3602 : row3602.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18263609/10000000), (2079763/1250000), (38936773/10000000)⟩],
    .empty⟩

theorem checked3603 : row3603.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18190869/10000000), (823829/500000), (19324407/5000000)⟩],
    .empty⟩

theorem checked3604 : row3604.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9044149/5000000), (16293279/10000000), (38340291/10000000)⟩],
    .empty⟩

theorem checked3605 : row3605.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17981617/10000000), (16109361/10000000), (1901423/500000)⟩],
    .empty⟩

theorem checked3606 : row3606.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17873659/10000000), (15927113/10000000), (37715239/10000000)⟩],
    .empty⟩

theorem checked3607 : row3607.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8876639/5000000), (1967181/1250000), (37393203/10000000)⟩],
    .empty⟩

theorem checked3608 : row3608.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8821101/5000000), (15557989/10000000), (18538443/5000000)⟩],
    .empty⟩

theorem checked3609 : row3609.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17358703/10000000), (307583/200000), (9112683/2500000)⟩],
    .empty⟩

theorem checked3610 : row3610.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17052131/10000000), (759351/500000), (8950087/2500000)⟩],
    .empty⟩

theorem checked3611 : row3611.check Seed.band08.val.rho (Seed.band08.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed257 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3598, checked3598⟩
  | ⟨1, _⟩ => ⟨row3599, checked3599⟩
  | ⟨2, _⟩ => ⟨row3600, checked3600⟩
  | ⟨3, _⟩ => ⟨row3601, checked3601⟩
  | ⟨4, _⟩ => ⟨row3602, checked3602⟩
  | ⟨5, _⟩ => ⟨row3603, checked3603⟩
  | ⟨6, _⟩ => ⟨row3604, checked3604⟩
  | ⟨7, _⟩ => ⟨row3605, checked3605⟩
  | ⟨8, _⟩ => ⟨row3606, checked3606⟩
  | ⟨9, _⟩ => ⟨row3607, checked3607⟩
  | ⟨10, _⟩ => ⟨row3608, checked3608⟩
  | ⟨11, _⟩ => ⟨row3609, checked3609⟩
  | ⟨12, _⟩ => ⟨row3610, checked3610⟩
  | ⟨13, _⟩ => ⟨row3611, checked3611⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
