module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2077961/2500000), (19305779/10000000), (23056181/10000000)⟩],
    .empty⟩

theorem checked3752 : row3752.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1054577/1250000), (9429567/5000000), (11587157/5000000)⟩],
    .empty⟩

theorem checked3753 : row3753.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2136257/2500000), (18346001/10000000), (2905139/1250000)⟩],
    .empty⟩

theorem checked3754 : row3754.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8635917/10000000), (17827097/10000000), (581467/250000)⟩],
    .empty⟩

theorem checked3755 : row3755.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4354197/5000000), (692137/400000), (23229131/10000000)⟩],
    .empty⟩

theorem checked3756 : row3756.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8761823/10000000), (671039/400000), (2894321/1250000)⟩],
    .empty⟩

theorem checked3757 : row3757.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8769791/10000000), (16219607/10000000), (11507363/5000000)⟩],
    .empty⟩

theorem checked3758 : row3758.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4392057/5000000), (1568757/1000000), (11428271/5000000)⟩],
    .empty⟩

theorem checked3759 : row3759.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8752979/10000000), (15134741/10000000), (22637627/10000000)⟩],
    .empty⟩

theorem checked3760 : row3760.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4350507/5000000), (7297041/5000000), (22380853/10000000)⟩],
    .empty⟩

theorem checked3761 : row3761.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(269739/312500), (14056023/10000000), (5522653/2500000)⟩],
    .empty⟩

theorem checked3762 : row3762.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4289587/5000000), (2713819/2000000), (21810167/10000000)⟩],
    .empty⟩

theorem checked3763 : row3763.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(267669/312500), (13216513/10000000), (21811237/10000000)⟩],
    .empty⟩

theorem checked3764 : row3764.check Seed.band08.val.rho (Seed.band08.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1682579/2000000), (12874187/10000000), (21462117/10000000)⟩],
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

end Sharp.Eighteen.Projection
