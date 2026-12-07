module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1395977/1000000), (20893681/10000000), (7066331/2500000)⟩],
    .empty⟩

theorem checked4172 : row4172.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(352659/250000), (5087451/2500000), (28221133/10000000)⟩],
    .empty⟩

theorem checked4173 : row4173.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7112297/5000000), (4950031/2500000), (7031459/2500000)⟩],
    .empty⟩

theorem checked4174 : row4174.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14267263/10000000), (2401347/1250000), (13976201/5000000)⟩],
    .empty⟩

theorem checked4175 : row4175.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(358171/250000), (9326451/5000000), (3470417/1250000)⟩],
    .empty⟩

theorem checked4176 : row4176.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1431591/1000000), (9030959/5000000), (13752713/5000000)⟩],
    .empty⟩

theorem checked4177 : row4177.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7135437/5000000), (3493231/2000000), (27204309/10000000)⟩],
    .empty⟩

theorem checked4178 : row4178.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7100913/5000000), (421847/250000), (5373653/2000000)⟩],
    .empty⟩

theorem checked4179 : row4179.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7052237/5000000), (16282517/10000000), (13248179/5000000)⟩,
     ⟨(1104029/1250000), (5190957/5000000), (8050309/5000000)⟩],
    .empty⟩

theorem checked4180 : row4180.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13935959/10000000), (15681041/10000000), (26063979/10000000)⟩,
     ⟨(8736157/10000000), (5001757/5000000), (3948153/2500000)⟩],
    .empty⟩

theorem checked4181 : row4181.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(689037/500000), (15110261/10000000), (6406041/2500000)⟩,
     ⟨(1078189/1250000), (385031/400000), (15463433/10000000)⟩],
    .empty⟩

theorem checked4182 : row4182.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13565979/10000000), (7258999/5000000), (2513359/1000000)⟩,
     ⟨(4247523/5000000), (9244979/10000000), (3773693/2500000)⟩],
    .empty⟩

theorem checked4183 : row4183.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1665533/1250000), (1740969/1250000), (4922621/2000000)⟩,
     ⟨(8350421/10000000), (4433147/5000000), (1470267/1000000)⟩],
    .empty⟩

theorem checked4184 : row4184.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4185 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3199533/2500000), (13363027/10000000), (5901277/2500000)⟩],
    .empty⟩

theorem checked4185 : row4185.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed298 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4172, checked4172⟩
  | ⟨1, _⟩ => ⟨row4173, checked4173⟩
  | ⟨2, _⟩ => ⟨row4174, checked4174⟩
  | ⟨3, _⟩ => ⟨row4175, checked4175⟩
  | ⟨4, _⟩ => ⟨row4176, checked4176⟩
  | ⟨5, _⟩ => ⟨row4177, checked4177⟩
  | ⟨6, _⟩ => ⟨row4178, checked4178⟩
  | ⟨7, _⟩ => ⟨row4179, checked4179⟩
  | ⟨8, _⟩ => ⟨row4180, checked4180⟩
  | ⟨9, _⟩ => ⟨row4181, checked4181⟩
  | ⟨10, _⟩ => ⟨row4182, checked4182⟩
  | ⟨11, _⟩ => ⟨row4183, checked4183⟩
  | ⟨12, _⟩ => ⟨row4184, checked4184⟩
  | ⟨13, _⟩ => ⟨row4185, checked4185⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
