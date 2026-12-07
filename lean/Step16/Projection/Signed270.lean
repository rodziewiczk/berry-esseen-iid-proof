module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7902397/10000000), (18986181/10000000), (2507897/1250000)⟩],
    .empty⟩

theorem checked3780 : row3780.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row3781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8092887/10000000), (18842631/10000000), (20342973/10000000)⟩],
    .empty⟩

theorem checked3781 : row3781.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row3782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4117521/5000000), (4581407/2500000), (10269233/5000000)⟩],
    .empty⟩

theorem checked3782 : row3782.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row3783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8395577/10000000), (2228961/1250000), (20710689/10000000)⟩],
    .empty⟩

theorem checked3783 : row3783.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row3784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8506341/10000000), (17302161/10000000), (10402629/5000000)⟩],
    .empty⟩

theorem checked3784 : row3784.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row3785 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8599083/10000000), (2095987/1250000), (10426101/5000000)⟩],
    .empty⟩

theorem checked3785 : row3785.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row3786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(542043/625000), (405747/250000), (20853317/10000000)⟩],
    .empty⟩

theorem checked3786 : row3786.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row3787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1090791/1250000), (7844551/5000000), (20810431/10000000)⟩],
    .empty⟩

theorem checked3787 : row3787.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row3788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8759557/10000000), (3030317/2000000), (10362789/5000000)⟩],
    .empty⟩

theorem checked3788 : row3788.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row3789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4427569/5000000), (14745539/10000000), (20766841/10000000)⟩],
    .empty⟩

theorem checked3789 : row3789.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row3790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8942637/10000000), (14428733/10000000), (2095127/1000000)⟩],
    .empty⟩

theorem checked3790 : row3790.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row3791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(450389/500000), (3523037/2500000), (21091503/10000000)⟩,
     ⟨(156421/312500), (96671/125000), (11520157/10000000)⟩],
    .empty⟩

theorem checked3791 : row3791.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row3792 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(905549/1000000), (2748383/2000000), (21191503/10000000)⟩],
    .empty⟩

theorem checked3792 : row3792.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row3793 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1784089/2000000), (1671839/1250000), (5228933/2500000)⟩],
    .empty⟩

theorem checked3793 : row3793.check Seed.band08.val.rho (Seed.band08.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed270 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3780, checked3780⟩
  | ⟨1, _⟩ => ⟨row3781, checked3781⟩
  | ⟨2, _⟩ => ⟨row3782, checked3782⟩
  | ⟨3, _⟩ => ⟨row3783, checked3783⟩
  | ⟨4, _⟩ => ⟨row3784, checked3784⟩
  | ⟨5, _⟩ => ⟨row3785, checked3785⟩
  | ⟨6, _⟩ => ⟨row3786, checked3786⟩
  | ⟨7, _⟩ => ⟨row3787, checked3787⟩
  | ⟨8, _⟩ => ⟨row3788, checked3788⟩
  | ⟨9, _⟩ => ⟨row3789, checked3789⟩
  | ⟨10, _⟩ => ⟨row3790, checked3790⟩
  | ⟨11, _⟩ => ⟨row3791, checked3791⟩
  | ⟨12, _⟩ => ⟨row3792, checked3792⟩
  | ⟨13, _⟩ => ⟨row3793, checked3793⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
