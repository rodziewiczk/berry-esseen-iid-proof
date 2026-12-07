module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(242781/250000), (19757847/10000000), (11027189/5000000)⟩],
    .empty⟩

theorem checked3766 : row3766.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4936859/5000000), (4829103/2500000), (5557959/2500000)⟩],
    .empty⟩

theorem checked3767 : row3767.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(78276/78125), (4697357/2500000), (22357767/10000000)⟩],
    .empty⟩

theorem checked3768 : row3768.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(254729/250000), (9145993/5000000), (11232957/5000000)⟩],
    .empty⟩

theorem checked3769 : row3769.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(514793/500000), (2219359/1250000), (22493893/10000000)⟩],
    .empty⟩

theorem checked3770 : row3770.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10381219/10000000), (1721417/1000000), (4495217/2000000)⟩],
    .empty⟩

theorem checked3771 : row3771.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(650091/625000), (16635891/10000000), (11191929/5000000)⟩],
    .empty⟩

theorem checked3772 : row3772.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2088377/2000000), (16090859/10000000), (69627/31250)⟩],
    .empty⟩

theorem checked3773 : row3773.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10420741/10000000), (15513647/10000000), (5527617/2500000)⟩],
    .empty⟩

theorem checked3774 : row3774.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10415041/10000000), (14973527/10000000), (21929331/10000000)⟩,
     ⟨(3000127/5000000), (4332587/5000000), (1265433/1000000)⟩],
    .empty⟩

theorem checked3775 : row3775.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10420447/10000000), (7256321/5000000), (21803917/10000000)⟩,
     ⟨(749103/1250000), (8378717/10000000), (6260523/5000000)⟩],
    .empty⟩

theorem checked3776 : row3776.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2093897/2000000), (14178351/10000000), (21904511/10000000)⟩,
     ⟨(3002471/5000000), (8125859/10000000), (776319/625000)⟩],
    .empty⟩

theorem checked3777 : row3777.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3778 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10500337/10000000), (13832007/10000000), (10983263/5000000)⟩,
     ⟨(6004239/10000000), (1967423/2500000), (12290237/10000000)⟩],
    .empty⟩

theorem checked3778 : row3778.check Seed.band08.val.rho (Seed.band08.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3779 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(41307/40000), (83997/62500), (5423189/2500000)⟩],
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

end Sharp.Step15.Projection
