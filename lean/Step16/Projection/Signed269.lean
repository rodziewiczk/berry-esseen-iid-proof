module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1099327/1250000), (30959/16000), (4341061/2000000)⟩],
    .empty⟩

theorem checked3766 : row3766.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8942987/10000000), (9470833/5000000), (5470893/2500000)⟩],
    .empty⟩

theorem checked3767 : row3767.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9108669/10000000), (18462921/10000000), (11018219/5000000)⟩],
    .empty⟩

theorem checked3768 : row3768.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4611501/5000000), (1794737/1000000), (22110419/10000000)⟩],
    .empty⟩

theorem checked3769 : row3769.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9318063/10000000), (17425927/10000000), (11067717/5000000)⟩],
    .empty⟩

theorem checked3770 : row3770.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9392791/10000000), (8449807/5000000), (22113477/10000000)⟩],
    .empty⟩

theorem checked3771 : row3771.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9412963/10000000), (16339831/10000000), (22020667/10000000)⟩],
    .empty⟩

theorem checked3772 : row3772.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9445003/10000000), (15806827/10000000), (2738881/1250000)⟩],
    .empty⟩

theorem checked3773 : row3773.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1891041/2000000), (15271983/10000000), (21760379/10000000)⟩],
    .empty⟩

theorem checked3774 : row3774.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9410413/10000000), (14721379/10000000), (21545697/10000000)⟩],
    .empty⟩

theorem checked3775 : row3775.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1881699/2000000), (1426879/1000000), (10704943/5000000)⟩],
    .empty⟩

theorem checked3776 : row3776.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9452183/10000000), (1394591/1000000), (85999/40000)⟩],
    .empty⟩

theorem checked3777 : row3777.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3778 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(74004/78125), (13605329/10000000), (2693171/1250000)⟩],
    .empty⟩

theorem checked3778 : row3778.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3779 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4651869/5000000), (13224979/10000000), (4248379/2000000)⟩],
    .empty⟩

theorem checked3779 : row3779.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed269 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3766, checked3766⟩
  | ⟨1, _⟩ => ⟨row3767, checked3767⟩
  | ⟨2, _⟩ => ⟨row3768, checked3768⟩
  | ⟨3, _⟩ => ⟨row3769, checked3769⟩
  | ⟨4, _⟩ => ⟨row3770, checked3770⟩
  | ⟨5, _⟩ => ⟨row3771, checked3771⟩
  | ⟨6, _⟩ => ⟨row3772, checked3772⟩
  | ⟨7, _⟩ => ⟨row3773, checked3773⟩
  | ⟨8, _⟩ => ⟨row3774, checked3774⟩
  | ⟨9, _⟩ => ⟨row3775, checked3775⟩
  | ⟨10, _⟩ => ⟨row3776, checked3776⟩
  | ⟨11, _⟩ => ⟨row3777, checked3777⟩
  | ⟨12, _⟩ => ⟨row3778, checked3778⟩
  | ⟨13, _⟩ => ⟨row3779, checked3779⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
