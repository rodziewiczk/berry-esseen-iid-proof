module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3212213/5000000), (27748/15625), (6712721/5000000)⟩],
    .empty⟩

theorem checked2506 : row2506.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6439397/10000000), (17665617/10000000), (13670863/10000000)⟩],
    .empty⟩

theorem checked2507 : row2507.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1282967/2000000), (4348929/2500000), (6969497/5000000)⟩],
    .empty⟩

theorem checked2508 : row2508.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6419377/10000000), (17284661/10000000), (7161373/5000000)⟩],
    .empty⟩

theorem checked2509 : row2509.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6422159/10000000), (17184359/10000000), (14708687/10000000)⟩,
     ⟨(1002637/2500000), (9678931/10000000), (4481679/5000000)⟩],
    .empty⟩

theorem checked2510 : row2510.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(639467/1000000), (8523189/5000000), (7525811/5000000)⟩,
     ⟨(100199/250000), (4760213/5000000), (1158391/1250000)⟩],
    .empty⟩

theorem checked2511 : row2511.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3203661/5000000), (2117231/1250000), (15421331/10000000)⟩,
     ⟨(4035041/10000000), (9362777/10000000), (9567331/10000000)⟩],
    .empty⟩

theorem checked2512 : row2512.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3186143/5000000), (16774959/10000000), (7864523/5000000)⟩,
     ⟨(821751/2000000), (574683/625000), (4878439/5000000)⟩],
    .empty⟩

theorem checked2513 : row2513.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6360513/10000000), (665017/400000), (16044191/10000000)⟩,
     ⟨(4178303/10000000), (4513/5000), (9917403/10000000)⟩],
    .empty⟩

theorem checked2514 : row2514.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(789907/1250000), (4109687/2500000), (163143/100000)⟩,
     ⟨(423831/1000000), (2212669/2500000), (10030809/10000000)⟩],
    .empty⟩

theorem checked2515 : row2515.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3175739/5000000), (16240619/10000000), (1656493/1000000)⟩,
     ⟨(1067527/2500000), (8686623/10000000), (10034693/10000000)⟩],
    .empty⟩

theorem checked2516 : row2516.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2517 : ProjectionRecord :=
  ⟨.live,
    [⟨(6439827/10000000), (16031389/10000000), (8397819/5000000)⟩,
     ⟨(4301643/10000000), (2131831/2500000), (10041409/10000000)⟩,
     ⟨(4187017/10000000), (8220073/10000000), (9460737/10000000)⟩,
     ⟨(4181767/10000000), (2050619/2500000), (9430923/10000000)⟩,
     ⟨(4181527/10000000), (8201637/10000000), (2357383/2500000)⟩,
     ⟨(1045379/2500000), (4100799/5000000), (2357367/2500000)⟩,
     ⟨(1045379/2500000), (8201597/10000000), (1885893/2000000)⟩,
     ⟨(1045379/2500000), (2050399/2500000), (1885893/2000000)⟩],
    .live ⟨⟨(82501496457354381631/182047299110000000000), (99545802652645618369/213144366547500000000)⟩, ⟨(18204729911/19954528574), (85257746619/79818114296)⟩, ⟨(1045379/2500000), (2050399/2500000), (1885893/2000000)⟩⟩⟩

theorem checked2517 : row2517.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2518 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1304553/2000000), (3952859/2500000), (4251509/2500000)⟩,
     ⟨(86589/200000), (4182467/5000000), (78397/78125)⟩,
     ⟨(4205617/10000000), (322071/400000), (73566/78125)⟩],
    .empty⟩

theorem checked2518 : row2518.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2519 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3287531/5000000), (3116233/2000000), (17120419/10000000)⟩,
     ⟨(1073751/2500000), (2048633/2500000), (4891293/5000000)⟩],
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

end Sharp.Step16.Projection
