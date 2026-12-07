module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11064903/10000000), (20375569/10000000), (13903773/5000000)⟩],
    .empty⟩

theorem checked4172 : row4172.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11185571/10000000), (309923/156250), (3471333/1250000)⟩],
    .empty⟩

theorem checked4173 : row4173.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2820663/2500000), (9644319/5000000), (13841049/5000000)⟩],
    .empty⟩

theorem checked4174 : row4174.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11325431/10000000), (18709277/10000000), (5504179/2000000)⟩],
    .empty⟩

theorem checked4175 : row4175.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11373829/10000000), (4538609/2500000), (27337441/10000000)⟩],
    .empty⟩

theorem checked4176 : row4176.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2842533/2500000), (17571459/10000000), (27089083/10000000)⟩],
    .empty⟩

theorem checked4177 : row4177.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11340019/10000000), (16985243/10000000), (209362/78125)⟩],
    .empty⟩

theorem checked4178 : row4178.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11288131/10000000), (8200411/5000000), (13235379/5000000)⟩],
    .empty⟩

theorem checked4179 : row4179.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2803201/2500000), (3166649/2000000), (26106839/10000000)⟩],
    .empty⟩

theorem checked4180 : row4180.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5543167/5000000), (15245517/10000000), (12843693/5000000)⟩],
    .empty⟩

theorem checked4181 : row4181.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5482369/5000000), (1468377/1000000), (25255833/10000000)⟩],
    .empty⟩

theorem checked4182 : row4182.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(215961/200000), (7051849/5000000), (24775909/10000000)⟩],
    .empty⟩

theorem checked4183 : row4183.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5305241/5000000), (13526929/10000000), (24266721/10000000)⟩],
    .empty⟩

theorem checked4184 : row4184.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10186861/10000000), (810979/625000), (581649/250000)⟩],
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

end Sharp.Eighteen.Projection
