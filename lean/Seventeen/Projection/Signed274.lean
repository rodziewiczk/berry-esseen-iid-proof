module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3785389/5000000), (19367321/10000000), (7990683/5000000)⟩],
    .empty⟩

theorem checked3836 : row3836.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row3837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1525787/2000000), (19265371/10000000), (16394519/10000000)⟩],
    .empty⟩

theorem checked3837 : row3837.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row3838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3772493/5000000), (2354907/1250000), (16734859/10000000)⟩],
    .empty⟩

theorem checked3838 : row3838.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row3839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7485561/10000000), (143992/78125), (8529347/5000000)⟩],
    .empty⟩

theorem checked3839 : row3839.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row3840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7414781/10000000), (9008737/5000000), (3465821/2000000)⟩],
    .empty⟩

theorem checked3840 : row3840.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row3841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1851323/2500000), (17821251/10000000), (8893717/5000000)⟩],
    .empty⟩

theorem checked3841 : row3841.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row3842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1882727/2500000), (17631627/10000000), (18240809/10000000)⟩],
    .empty⟩

theorem checked3842 : row3842.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row3843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7735483/10000000), (17444479/10000000), (1868271/1000000)⟩],
    .empty⟩

theorem checked3843 : row3843.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row3844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1975071/2500000), (3441767/2000000), (9530721/5000000)⟩],
    .empty⟩

theorem checked3844 : row3844.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row3845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8084889/10000000), (33959/20000), (9713979/5000000)⟩,
     ⟨(317197/625000), (1843999/2000000), (11411143/10000000)⟩],
    .empty⟩

theorem checked3845 : row3845.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row3846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8224001/10000000), (835043/500000), (1972791/1000000)⟩,
     ⟨(5107491/10000000), (4497237/5000000), (5690823/5000000)⟩],
    .empty⟩

theorem checked3846 : row3846.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row3847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8348239/10000000), (820099/500000), (19987479/10000000)⟩,
     ⟨(205189/400000), (8762097/10000000), (5661429/5000000)⟩],
    .empty⟩

theorem checked3847 : row3847.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row3848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8456523/10000000), (3216771/2000000), (20206107/10000000)⟩,
     ⟨(1285393/2500000), (4261877/5000000), (2808387/2500000)⟩],
    .empty⟩

theorem checked3848 : row3848.check Seed.band08.val.rho (Seed.band08.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row3849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8481801/10000000), (7859343/5000000), (5069053/2500000)⟩,
     ⟨(1277461/2500000), (258493/312500), (5502127/5000000)⟩],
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

end Sharp.Seventeen.Projection
