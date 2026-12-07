module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7168097/10000000), (766251/400000), (7083107/5000000)⟩],
    .empty⟩

theorem checked3416 : row3416.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row3417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7229467/10000000), (19144661/10000000), (2899691/2000000)⟩],
    .empty⟩

theorem checked3417 : row3417.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row3418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7259091/10000000), (1187773/625000), (7482977/5000000)⟩],
    .empty⟩

theorem checked3418 : row3418.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row3419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7267987/10000000), (18921149/10000000), (15470779/10000000)⟩],
    .empty⟩

theorem checked3419 : row3419.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row3420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1453967/2000000), (18818621/10000000), (39891/25000)⟩],
    .empty⟩

theorem checked3420 : row3420.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row3421 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1453223/2000000), (4674537/2500000), (513111/312500)⟩],
    .empty⟩

theorem checked3421 : row3421.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row3422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3627507/5000000), (3711609/2000000), (4214149/2500000)⟩],
    .empty⟩

theorem checked3422 : row3422.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row3423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7239343/10000000), (18400891/10000000), (863427/500000)⟩,
     ⟨(4853913/10000000), (1027951/1000000), (2164087/2000000)⟩],
    .empty⟩

theorem checked3423 : row3423.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row3424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7217129/10000000), (3644967/2000000), (2206489/1250000)⟩,
     ⟨(38564/78125), (10072289/10000000), (11003623/10000000)⟩],
    .empty⟩

theorem checked3424 : row3424.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row3425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3582593/5000000), (9004157/5000000), (17983753/10000000)⟩,
     ⟨(5016317/10000000), (9856571/10000000), (11167683/10000000)⟩],
    .empty⟩

theorem checked3425 : row3425.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row3426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(726089/1000000), (17797983/10000000), (9154853/5000000)⟩,
     ⟨(5058347/10000000), (9664491/10000000), (11193463/10000000)⟩],
    .empty⟩

theorem checked3426 : row3426.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row3427 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7366379/10000000), (4386979/2500000), (4645711/2500000)⟩,
     ⟨(5085061/10000000), (9468489/10000000), (11163417/10000000)⟩],
    .empty⟩

theorem checked3427 : row3427.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row3428 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3731551/5000000), (1728189/1000000), (75303/40000)⟩,
     ⟨(638191/1250000), (4633771/5000000), (5556041/5000000)⟩],
    .empty⟩

theorem checked3428 : row3428.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row3429 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(470951/625000), (8500273/5000000), (9497051/5000000)⟩,
     ⟨(316647/625000), (9059641/10000000), (10831947/10000000)⟩],
    .empty⟩

theorem checked3429 : row3429.check Seed.band07.val.rho (Seed.band07.val.signs[20]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed244 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[20]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3416, checked3416⟩
  | ⟨1, _⟩ => ⟨row3417, checked3417⟩
  | ⟨2, _⟩ => ⟨row3418, checked3418⟩
  | ⟨3, _⟩ => ⟨row3419, checked3419⟩
  | ⟨4, _⟩ => ⟨row3420, checked3420⟩
  | ⟨5, _⟩ => ⟨row3421, checked3421⟩
  | ⟨6, _⟩ => ⟨row3422, checked3422⟩
  | ⟨7, _⟩ => ⟨row3423, checked3423⟩
  | ⟨8, _⟩ => ⟨row3424, checked3424⟩
  | ⟨9, _⟩ => ⟨row3425, checked3425⟩
  | ⟨10, _⟩ => ⟨row3426, checked3426⟩
  | ⟨11, _⟩ => ⟨row3427, checked3427⟩
  | ⟨12, _⟩ => ⟨row3428, checked3428⟩
  | ⟨13, _⟩ => ⟨row3429, checked3429⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
