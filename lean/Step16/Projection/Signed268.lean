module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9689087/10000000), (3921247/2000000), (5833917/2500000)⟩],
    .empty⟩

theorem checked3752 : row3752.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4915011/5000000), (19157863/10000000), (5862217/2500000)⟩],
    .empty⟩

theorem checked3753 : row3753.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4976273/5000000), (4660853/2500000), (5877773/2500000)⟩],
    .empty⟩

theorem checked3754 : row3754.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(314229/312500), (4530817/2500000), (23524429/10000000)⟩],
    .empty⟩

theorem checked3755 : row3755.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10137353/10000000), (8799209/5000000), (939639/400000)⟩],
    .empty⟩

theorem checked3756 : row3756.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5098943/5000000), (8534917/5000000), (23412819/10000000)⟩],
    .empty⟩

theorem checked3757 : row3757.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2040599/2000000), (16509269/10000000), (11633447/5000000)⟩],
    .empty⟩

theorem checked3758 : row3758.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5109683/5000000), (3195229/2000000), (23105723/10000000)⟩],
    .empty⟩

theorem checked3759 : row3759.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2036067/2000000), (15413191/10000000), (22881373/10000000)⟩],
    .empty⟩

theorem checked3760 : row3760.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10116759/10000000), (14863577/10000000), (22618737/10000000)⟩],
    .empty⟩

theorem checked3761 : row3761.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10034577/10000000), (1432143/1000000), (22323683/10000000)⟩],
    .empty⟩

theorem checked3762 : row3762.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1246363/1250000), (1382943/1000000), (4407609/2000000)⟩],
    .empty⟩

theorem checked3763 : row3763.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3764 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4974009/5000000), (6735819/5000000), (688551/312500)⟩],
    .empty⟩

theorem checked3764 : row3764.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3765 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9771489/10000000), (13126073/10000000), (216829/100000)⟩],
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

end Sharp.Step16.Projection
