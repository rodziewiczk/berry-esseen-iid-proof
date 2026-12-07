module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8210411/10000000), (19503741/10000000), (8063899/5000000)⟩],
    .empty⟩

theorem checked3836 : row3836.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8277121/10000000), (2425483/1250000), (16541841/10000000)⟩],
    .empty⟩

theorem checked3837 : row3837.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(409497/500000), (9489429/5000000), (1688107/1000000)⟩],
    .empty⟩

theorem checked3838 : row3838.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8131511/10000000), (18573697/10000000), (8602927/5000000)⟩],
    .empty⟩

theorem checked3839 : row3839.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1611801/2000000), (18161781/10000000), (4368919/2500000)⟩],
    .empty⟩

theorem checked3840 : row3840.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4025697/5000000), (8983721/5000000), (17933737/10000000)⟩],
    .empty⟩

theorem checked3841 : row3841.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8181993/10000000), (17778469/10000000), (18385641/10000000)⟩],
    .empty⟩

theorem checked3842 : row3842.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(420103/500000), (17593557/10000000), (9413841/5000000)⟩],
    .empty⟩

theorem checked3843 : row3843.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8577573/10000000), (4339657/2500000), (30008/15625)⟩,
     ⟨(5400581/10000000), (9552131/10000000), (458673/400000)⟩],
    .empty⟩

theorem checked3844 : row3844.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8776993/10000000), (17132083/10000000), (305819/156250)⟩,
     ⟨(2747637/5000000), (291853/312500), (11613583/10000000)⟩],
    .empty⟩

theorem checked3845 : row3845.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2231283/2500000), (16854199/10000000), (19871269/10000000)⟩,
     ⟨(5534263/10000000), (455687/500000), (2318979/2000000)⟩],
    .empty⟩

theorem checked3846 : row3846.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(362297/400000), (16556081/10000000), (2516231/1250000)⟩,
     ⟨(278127/500000), (4440517/5000000), (180429/156250)⟩],
    .empty⟩

theorem checked3847 : row3847.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2293181/2500000), (16238713/10000000), (4069519/2000000)⟩,
     ⟨(22319/40000), (864207/1000000), (11470079/10000000)⟩],
    .empty⟩

theorem checked3848 : row3848.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2299207/2500000), (3968051/2500000), (20415271/10000000)⟩,
     ⟨(552311/1000000), (4194057/5000000), (1117303/1000000)⟩],
    .empty⟩

theorem checked3849 : row3849.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed274 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3836, checked3836⟩
  | ⟨1, _⟩ => ⟨row3837, checked3837⟩
  | ⟨2, _⟩ => ⟨row3838, checked3838⟩
  | ⟨3, _⟩ => ⟨row3839, checked3839⟩
  | ⟨4, _⟩ => ⟨row3840, checked3840⟩
  | ⟨5, _⟩ => ⟨row3841, checked3841⟩
  | ⟨6, _⟩ => ⟨row3842, checked3842⟩
  | ⟨7, _⟩ => ⟨row3843, checked3843⟩
  | ⟨8, _⟩ => ⟨row3844, checked3844⟩
  | ⟨9, _⟩ => ⟨row3845, checked3845⟩
  | ⟨10, _⟩ => ⟨row3846, checked3846⟩
  | ⟨11, _⟩ => ⟨row3847, checked3847⟩
  | ⟨12, _⟩ => ⟨row3848, checked3848⟩
  | ⟨13, _⟩ => ⟨row3849, checked3849⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
