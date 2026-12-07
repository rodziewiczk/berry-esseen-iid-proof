module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2970581/2500000), (10260251/5000000), (1396767/500000)⟩],
    .empty⟩

theorem checked4172 : row4172.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12010547/10000000), (19979071/10000000), (27896409/10000000)⟩],
    .empty⟩

theorem checked4173 : row4173.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12113783/10000000), (19431737/10000000), (5561191/2000000)⟩],
    .empty⟩

theorem checked4174 : row4174.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12156951/10000000), (9424771/5000000), (13820647/5000000)⟩],
    .empty⟩

theorem checked4175 : row4175.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(610429/500000), (9146929/5000000), (13728133/5000000)⟩],
    .empty⟩

theorem checked4176 : row4176.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12203049/10000000), (4427147/2500000), (2720519/1000000)⟩],
    .empty⟩

theorem checked4177 : row4177.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(608449/500000), (17119659/10000000), (26911511/10000000)⟩],
    .empty⟩

theorem checked4178 : row4178.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12112349/10000000), (2066623/1250000), (332269/125000)⟩],
    .empty⟩

theorem checked4179 : row4179.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2406171/2000000), (3989661/2500000), (26215323/10000000)⟩],
    .empty⟩

theorem checked4180 : row4180.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2973199/2500000), (240109/156250), (2579219/1000000)⟩],
    .empty⟩

theorem checked4181 : row4181.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5880881/5000000), (740133/500000), (25358299/10000000)⟩],
    .empty⟩

theorem checked4182 : row4182.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2316317/2000000), (3554767/2500000), (12437659/5000000)⟩],
    .empty⟩

theorem checked4183 : row4183.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2275773/2000000), (340961/250000), (24362911/10000000)⟩],
    .empty⟩

theorem checked4184 : row4184.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10925909/10000000), (523333/400000), (934403/400000)⟩],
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

end Sharp.Seventeen.Projection
