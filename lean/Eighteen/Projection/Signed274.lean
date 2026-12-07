module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1405233/2000000), (3850419/2000000), (15857547/10000000)⟩],
    .empty⟩

theorem checked3836 : row3836.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7077371/10000000), (19148317/10000000), (16269879/10000000)⟩],
    .empty⟩

theorem checked3837 : row3837.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(139931/200000), (4680301/2500000), (8305563/5000000)⟩],
    .empty⟩

theorem checked3838 : row3838.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(693687/1000000), (4577549/2500000), (8467047/5000000)⟩],
    .empty⟩

theorem checked3839 : row3839.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6867997/10000000), (8947653/5000000), (8602493/5000000)⟩],
    .empty⟩

theorem checked3840 : row3840.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1371429/2000000), (17697417/10000000), (1103969/625000)⟩],
    .empty⟩

theorem checked3841 : row3841.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1744507/2500000), (8753611/5000000), (9059069/5000000)⟩],
    .empty⟩

theorem checked3842 : row3842.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3584581/5000000), (1731811/1000000), (9279941/5000000)⟩],
    .empty⟩

theorem checked3843 : row3843.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1464897/2000000), (17081841/10000000), (473493/250000)⟩],
    .empty⟩

theorem checked3844 : row3844.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3748179/5000000), (8425043/5000000), (3861111/2000000)⟩],
    .empty⟩

theorem checked3845 : row3845.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7627479/10000000), (4142697/2500000), (1225403/625000)⟩,
     ⟨(1186787/2500000), (8894733/10000000), (5603769/5000000)⟩],
    .empty⟩

theorem checked3846 : row3846.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7744587/10000000), (3254249/2000000), (3973373/2000000)⟩,
     ⟨(1191263/2500000), (8662707/10000000), (11139853/10000000)⟩],
    .empty⟩

theorem checked3847 : row3847.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7846661/10000000), (7976231/5000000), (20086249/10000000)⟩,
     ⟨(477323/1000000), (8424983/10000000), (11041283/10000000)⟩],
    .empty⟩

theorem checked3848 : row3848.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3849 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(39363/50000), (15588451/10000000), (20158447/10000000)⟩],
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

end Sharp.Eighteen.Projection
