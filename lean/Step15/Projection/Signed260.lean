module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3772037/2000000), (19396923/10000000), (3653797/1000000)⟩],
    .empty⟩

theorem checked3640 : row3640.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4695823/2500000), (9515673/5000000), (36161671/10000000)⟩],
    .empty⟩

theorem checked3641 : row3641.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3738627/2000000), (18650957/10000000), (7154361/2000000)⟩],
    .empty⟩

theorem checked3642 : row3642.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18586273/10000000), (18268631/10000000), (35366711/10000000)⟩],
    .empty⟩

theorem checked3643 : row3643.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18470547/10000000), (3578067/2000000), (2184471/625000)⟩],
    .empty⟩

theorem checked3644 : row3644.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18339131/10000000), (8755403/5000000), (34522497/10000000)⟩],
    .empty⟩

theorem checked3645 : row3645.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1816267/1000000), (4276993/2500000), (17031143/5000000)⟩],
    .empty⟩

theorem checked3646 : row3646.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3647 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1125533/625000), (523303/312500), (6722341/2000000)⟩,
     ⟨(122443/100000), (2449237/2000000), (264669/125000)⟩],
    .empty⟩

theorem checked3647 : row3647.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(35693/20000), (4096817/2500000), (41441/12500)⟩,
     ⟨(2431469/2000000), (11978509/10000000), (20845351/10000000)⟩],
    .empty⟩

theorem checked3648 : row3648.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2204453/1250000), (16003049/10000000), (16330639/5000000)⟩,
     ⟨(12055553/10000000), (11706679/10000000), (2561407/1250000)⟩],
    .empty⟩

theorem checked3649 : row3649.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17407991/10000000), (15616217/10000000), (8039139/2500000)⟩,
     ⟨(1493687/1250000), (11435913/10000000), (2013339/1000000)⟩],
    .empty⟩

theorem checked3650 : row3650.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(86093/50000), (3053221/2000000), (31671737/10000000)⟩,
     ⟨(11872757/10000000), (11173479/10000000), (2480859/1250000)⟩],
    .empty⟩

theorem checked3651 : row3651.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16848041/10000000), (743993/500000), (15475853/5000000)⟩,
     ⟨(5851429/5000000), (5444643/5000000), (19349637/10000000)⟩],
    .empty⟩

theorem checked3652 : row3652.check Seed.band08.val.rho (Seed.band08.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16260763/10000000), (7249011/5000000), (14933123/5000000)⟩],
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

end Sharp.Step15.Projection
