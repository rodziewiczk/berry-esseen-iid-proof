module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3402 : ProjectionRecord :=
  ⟨.defect,
    [⟨(216061/250000), (19298507/10000000), (15031669/10000000)⟩],
    .empty⟩

theorem checked3402 : row3402.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3403 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1736951/2000000), (19214649/10000000), (15375993/10000000)⟩],
    .empty⟩

theorem checked3403 : row3403.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3404 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4325377/5000000), (9438769/5000000), (15727951/10000000)⟩],
    .empty⟩

theorem checked3404 : row3404.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3405 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8625823/10000000), (18594791/10000000), (3217997/2000000)⟩],
    .empty⟩

theorem checked3405 : row3405.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3406 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2159597/2500000), (4623371/2500000), (16594029/10000000)⟩,
     ⟨(337171/625000), (10683751/10000000), (2018349/2000000)⟩],
    .empty⟩

theorem checked3406 : row3406.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3407 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4320037/5000000), (3674057/2000000), (17070097/10000000)⟩,
     ⟨(336893/625000), (5245573/5000000), (2625811/2500000)⟩],
    .empty⟩

theorem checked3407 : row3407.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3408 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1727493/2000000), (729211/400000), (4380407/2500000)⟩,
     ⟨(2762659/5000000), (514513/500000), (10891329/10000000)⟩],
    .empty⟩

theorem checked3408 : row3408.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3409 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2156221/2500000), (4517263/2500000), (17942433/10000000)⟩,
     ⟨(176881/312500), (201647/200000), (11173853/10000000)⟩],
    .empty⟩

theorem checked3409 : row3409.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3410 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2172223/2500000), (279077/156250), (3661131/2000000)⟩,
     ⟨(5780021/10000000), (494353/500000), (11403151/10000000)⟩],
    .empty⟩

theorem checked3410 : row3410.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3411 : ProjectionRecord :=
  ⟨.defect,
    [⟨(554971/625000), (3532681/2000000), (933357/500000)⟩,
     ⟨(236039/400000), (9701173/10000000), (726729/625000)⟩],
    .empty⟩

theorem checked3411 : row3411.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3412 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9023533/10000000), (2177463/1250000), (1896971/1000000)⟩,
     ⟨(1488119/2500000), (9504697/10000000), (11643729/10000000)⟩],
    .empty⟩

theorem checked3412 : row3412.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3413 : ProjectionRecord :=
  ⟨.live,
    [⟨(1831317/2000000), (857953/500000), (19240997/10000000)⟩,
     ⟨(1499077/2500000), (9302187/10000000), (11639329/10000000)⟩,
     ⟨(5734773/10000000), (1768153/2000000), (1335467/1250000)⟩,
     ⟨(285879/500000), (352051/400000), (424487/400000)⟩,
     ⟨(5716463/10000000), (2199643/2500000), (662963/625000)⟩,
     ⟨(571639/1000000), (4399197/5000000), (1325887/1250000)⟩,
     ⟨(1143277/2000000), (8798383/10000000), (2651769/2500000)⟩,
     ⟨(1143277/2000000), (4399191/5000000), (424283/400000)⟩],
    .live ⟨⟨(20044453099801408439/44896995371250000000), (24852542271448591561/53742265929062500000)⟩, ⟨(35917596297/39881859352), (171975250973/159527437408)⟩, ⟨(1143277/2000000), (4399191/5000000), (424283/400000)⟩⟩⟩

theorem checked3413 : row3413.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3414 : ProjectionRecord :=
  ⟨.live,
    [⟨(463881/500000), (16882143/10000000), (19480423/10000000)⟩,
     ⟨(1501683/2500000), (9094223/10000000), (5770441/5000000)⟩,
     ⟨(5744057/10000000), (172397/200000), (5288027/5000000)⟩,
     ⟨(5726107/10000000), (1716181/2000000), (10501903/10000000)⟩,
     ⟨(2862449/5000000), (8578153/10000000), (5248397/5000000)⟩,
     ⟨(357801/625000), (4288983/5000000), (164007/156250)⟩,
     ⟨(5724811/10000000), (8577953/10000000), (419857/400000)⟩,
     ⟨(572481/1000000), (268061/312500), (1312053/1250000)⟩],
    .live ⟨⟨(19687756194801408439/44540298466250000000), (24852542271448591561/53384742654062500000)⟩, ⟨(35632238773/39881859352), (170831176493/159527437408)⟩, ⟨(572481/1000000), (268061/312500), (1312053/1250000)⟩⟩⟩

theorem checked3414 : row3414.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3415 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9359157/10000000), (16589683/10000000), (3925311/2000000)⟩,
     ⟨(739141/1250000), (4433419/5000000), (2232873/2000000)⟩],
    .empty⟩

theorem checked3415 : row3415.check Seed.band07.val.rho (Seed.band07.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed243 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3402, checked3402⟩
  | ⟨1, _⟩ => ⟨row3403, checked3403⟩
  | ⟨2, _⟩ => ⟨row3404, checked3404⟩
  | ⟨3, _⟩ => ⟨row3405, checked3405⟩
  | ⟨4, _⟩ => ⟨row3406, checked3406⟩
  | ⟨5, _⟩ => ⟨row3407, checked3407⟩
  | ⟨6, _⟩ => ⟨row3408, checked3408⟩
  | ⟨7, _⟩ => ⟨row3409, checked3409⟩
  | ⟨8, _⟩ => ⟨row3410, checked3410⟩
  | ⟨9, _⟩ => ⟨row3411, checked3411⟩
  | ⟨10, _⟩ => ⟨row3412, checked3412⟩
  | ⟨11, _⟩ => ⟨row3413, checked3413⟩
  | ⟨12, _⟩ => ⟨row3414, checked3414⟩
  | ⟨13, _⟩ => ⟨row3415, checked3415⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
