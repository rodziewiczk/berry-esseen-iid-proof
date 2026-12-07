module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1088637/2000000), (4347667/2500000), (6551027/5000000)⟩],
    .empty⟩

theorem checked2506 : row2506.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5471291/10000000), (4332279/2500000), (13367483/10000000)⟩],
    .empty⟩

theorem checked2507 : row2507.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5435983/10000000), (2131647/1250000), (13618299/10000000)⟩],
    .empty⟩

theorem checked2508 : row2508.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5453707/10000000), (16963809/10000000), (7008363/5000000)⟩],
    .empty⟩

theorem checked2509 : row2509.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5456279/10000000), (21087/12500), (112553/78125)⟩],
    .empty⟩

theorem checked2510 : row2510.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5455123/10000000), (8381111/5000000), (14780169/10000000)⟩],
    .empty⟩

theorem checked2511 : row2511.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1357509/2500000), (16619493/10000000), (7556329/5000000)⟩],
    .empty⟩

theorem checked2512 : row2512.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2718297/5000000), (1650241/1000000), (15466843/10000000)⟩,
     ⟨(221131/625000), (8983829/10000000), (592003/625000)⟩],
    .empty⟩

theorem checked2513 : row2513.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5405009/10000000), (1020893/625000), (126099/80000)⟩,
     ⟨(1797861/5000000), (8819143/10000000), (15399/16000)⟩],
    .empty⟩

theorem checked2514 : row2514.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5391267/10000000), (8088329/5000000), (16061547/10000000)⟩,
     ⟨(3647099/10000000), (4326457/5000000), (4869907/5000000)⟩],
    .empty⟩

theorem checked2515 : row2515.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5426221/10000000), (15984361/10000000), (3263583/2000000)⟩,
     ⟨(1836353/5000000), (4247137/5000000), (9736563/10000000)⟩],
    .empty⟩

theorem checked2516 : row2516.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2752749/5000000), (986279/625000), (16554079/10000000)⟩,
     ⟨(3697127/10000000), (8338581/10000000), (389267/400000)⟩],
    .empty⟩

theorem checked2517 : row2517.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5579971/10000000), (15565351/10000000), (8384817/5000000)⟩,
     ⟨(3718191/10000000), (4089833/5000000), (9712917/10000000)⟩],
    .empty⟩

theorem checked2518 : row2518.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2519 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5625743/10000000), (3834859/2500000), (3376627/2000000)⟩,
     ⟨(3709671/10000000), (2003563/2500000), (9555771/10000000)⟩],
    .empty⟩

theorem checked2519 : row2519.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed179 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2506, checked2506⟩
  | ⟨1, _⟩ => ⟨row2507, checked2507⟩
  | ⟨2, _⟩ => ⟨row2508, checked2508⟩
  | ⟨3, _⟩ => ⟨row2509, checked2509⟩
  | ⟨4, _⟩ => ⟨row2510, checked2510⟩
  | ⟨5, _⟩ => ⟨row2511, checked2511⟩
  | ⟨6, _⟩ => ⟨row2512, checked2512⟩
  | ⟨7, _⟩ => ⟨row2513, checked2513⟩
  | ⟨8, _⟩ => ⟨row2514, checked2514⟩
  | ⟨9, _⟩ => ⟨row2515, checked2515⟩
  | ⟨10, _⟩ => ⟨row2516, checked2516⟩
  | ⟨11, _⟩ => ⟨row2517, checked2517⟩
  | ⟨12, _⟩ => ⟨row2518, checked2518⟩
  | ⟨13, _⟩ => ⟨row2519, checked2519⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
