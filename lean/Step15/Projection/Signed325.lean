module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2741391/1250000), (1326153/625000), (38922883/10000000)⟩],
    .empty⟩

theorem checked4550 : row4550.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row4551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5450547/2500000), (4137347/2000000), (38405553/10000000)⟩],
    .empty⟩

theorem checked4551 : row4551.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row4552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(867967/400000), (10095143/5000000), (37894903/10000000)⟩],
    .empty⟩

theorem checked4552 : row4552.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row4553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10782911/5000000), (9844741/5000000), (9340129/2500000)⟩,
     ⟨(14277059/10000000), (14402729/10000000), (24063489/10000000)⟩],
    .empty⟩

theorem checked4553 : row4553.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row4554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21367457/10000000), (383209/200000), (2299023/625000)⟩,
     ⟨(14322687/10000000), (3505479/2500000), (23908369/10000000)⟩],
    .empty⟩

theorem checked4554 : row4554.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row4555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10576681/5000000), (9318727/5000000), (9048533/2500000)⟩,
     ⟨(2843423/2000000), (3410883/2500000), (2346703/1000000)⟩],
    .empty⟩

theorem checked4555 : row4555.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row4556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(261927/125000), (18141319/10000000), (4450861/1250000)⟩,
     ⟨(2820441/2000000), (6634807/5000000), (11512031/5000000)⟩],
    .empty⟩

theorem checked4556 : row4556.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row4557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10347103/5000000), (4407577/2500000), (34982177/10000000)⟩,
     ⟨(2792959/2000000), (6446057/5000000), (22547947/10000000)⟩],
    .empty⟩

theorem checked4557 : row4557.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row4558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2042041/1000000), (17132647/10000000), (34345819/10000000)⟩,
     ⟨(13815133/10000000), (1251767/1000000), (11030033/5000000)⟩],
    .empty⟩

theorem checked4558 : row4558.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row4559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10062233/5000000), (1663531/1000000), (421171/125000)⟩,
     ⟨(13653837/10000000), (6073371/5000000), (10779187/5000000)⟩],
    .empty⟩

theorem checked4559 : row4559.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row4560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19774097/10000000), (16117073/10000000), (6601731/2000000)⟩,
     ⟨(13471977/10000000), (11774041/10000000), (5257073/2500000)⟩],
    .empty⟩

theorem checked4560 : row4560.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row4561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19447423/10000000), (976793/625000), (16166529/5000000)⟩,
     ⟨(6643823/5000000), (11410063/10000000), (1281473/625000)⟩],
    .empty⟩

theorem checked4561 : row4561.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row4562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2367839/1250000), (3029039/2000000), (3925597/1250000)⟩,
     ⟨(2596741/2000000), (11028101/10000000), (4934021/2500000)⟩],
    .empty⟩

theorem checked4562 : row4562.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row4563 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2259733/1250000), (7321927/5000000), (29965827/10000000)⟩],
    .empty⟩

theorem checked4563 : row4563.check Seed.band10.val.rho (Seed.band10.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed325 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4550, checked4550⟩
  | ⟨1, _⟩ => ⟨row4551, checked4551⟩
  | ⟨2, _⟩ => ⟨row4552, checked4552⟩
  | ⟨3, _⟩ => ⟨row4553, checked4553⟩
  | ⟨4, _⟩ => ⟨row4554, checked4554⟩
  | ⟨5, _⟩ => ⟨row4555, checked4555⟩
  | ⟨6, _⟩ => ⟨row4556, checked4556⟩
  | ⟨7, _⟩ => ⟨row4557, checked4557⟩
  | ⟨8, _⟩ => ⟨row4558, checked4558⟩
  | ⟨9, _⟩ => ⟨row4559, checked4559⟩
  | ⟨10, _⟩ => ⟨row4560, checked4560⟩
  | ⟨11, _⟩ => ⟨row4561, checked4561⟩
  | ⟨12, _⟩ => ⟨row4562, checked4562⟩
  | ⟨13, _⟩ => ⟨row4563, checked4563⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
