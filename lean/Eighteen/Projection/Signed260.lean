module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15149691/10000000), (4713841/2500000), (36087049/10000000)⟩],
    .empty⟩

theorem checked3640 : row3640.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15093299/10000000), (18505967/10000000), (35724303/10000000)⟩],
    .empty⟩

theorem checked3641 : row3641.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15025791/10000000), (9070559/5000000), (35347431/10000000)⟩],
    .empty⟩

theorem checked3642 : row3642.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7472941/5000000), (888761/500000), (34955929/10000000)⟩],
    .empty⟩

theorem checked3643 : row3643.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14856951/10000000), (4352859/2500000), (34552703/10000000)⟩],
    .empty⟩

theorem checked3644 : row3644.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14731393/10000000), (4256799/2500000), (533091/156250)⟩],
    .empty⟩

theorem checked3645 : row3645.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7311229/5000000), (1667879/1000000), (16845403/5000000)⟩],
    .empty⟩

theorem checked3646 : row3646.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14502681/10000000), (8165109/5000000), (33251707/10000000)⟩],
    .empty⟩

theorem checked3647 : row3647.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(717481/500000), (1596149/1000000), (8196103/2500000)⟩],
    .empty⟩

theorem checked3648 : row3648.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14213173/10000000), (7808439/5000000), (8081407/2500000)⟩],
    .empty⟩

theorem checked3649 : row3649.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14043673/10000000), (7626123/5000000), (31839287/10000000)⟩],
    .empty⟩

theorem checked3650 : row3650.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1736359/1250000), (1863923/1250000), (50179/16000)⟩],
    .empty⟩

theorem checked3651 : row3651.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6800591/5000000), (1818827/1250000), (6129921/2000000)⟩],
    .empty⟩

theorem checked3652 : row3652.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6564849/5000000), (1773001/1250000), (29580239/10000000)⟩],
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

end Sharp.Eighteen.Projection
