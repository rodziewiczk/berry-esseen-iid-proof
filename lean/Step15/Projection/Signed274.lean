module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4490881/5000000), (19679797/10000000), (3263797/2000000)⟩],
    .empty⟩

theorem checked3836 : row3836.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4528211/5000000), (19574673/10000000), (8373021/5000000)⟩],
    .empty⟩

theorem checked3837 : row3837.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9007267/10000000), (19182363/10000000), (17129089/10000000)⟩],
    .empty⟩

theorem checked3838 : row3838.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1782169/2000000), (146486/78125), (8717717/5000000)⟩],
    .empty⟩

theorem checked3839 : row3839.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1104693/1250000), (1834053/1000000), (2214753/1250000)⟩],
    .empty⟩

theorem checked3840 : row3840.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1766613/2000000), (1814873/1000000), (2273833/1250000)⟩],
    .empty⟩

theorem checked3841 : row3841.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9044941/10000000), (899499/500000), (2335699/1250000)⟩],
    .empty⟩

theorem checked3842 : row3842.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9253381/10000000), (17778901/10000000), (4779009/2500000)⟩,
     ⟨(2906661/5000000), (2480119/2500000), (11604129/10000000)⟩],
    .empty⟩

theorem checked3843 : row3843.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9493481/10000000), (1757769/1000000), (19540747/10000000)⟩,
     ⟨(298423/500000), (9719697/10000000), (2973781/2500000)⟩],
    .empty⟩

theorem checked3844 : row3844.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9677377/10000000), (1732209/1000000), (4974051/2500000)⟩,
     ⟨(1519599/2500000), (9504159/10000000), (12053067/10000000)⟩],
    .empty⟩

theorem checked3845 : row3845.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9885413/10000000), (17075221/10000000), (2530081/1250000)⟩,
     ⟨(1226227/2000000), (9284281/10000000), (2411803/2000000)⟩],
    .empty⟩

theorem checked3846 : row3846.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5018859/5000000), (838917/500000), (20517649/10000000)⟩,
     ⟨(6168891/10000000), (905289/1000000), (1503367/1250000)⟩],
    .empty⟩

theorem checked3847 : row3847.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10172147/10000000), (8231083/5000000), (10377299/5000000)⟩,
     ⟨(774309/1250000), (1762973/2000000), (11965483/10000000)⟩],
    .empty⟩

theorem checked3848 : row3848.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3849 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5105317/5000000), (4024353/2500000), (20846841/10000000)⟩,
     ⟨(6089647/10000000), (8560837/10000000), (11557971/10000000)⟩],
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

end Sharp.Step15.Projection
