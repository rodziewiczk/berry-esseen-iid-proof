module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7375361/10000000), (4845763/2500000), (9107467/5000000)⟩],
    .empty⟩

theorem checked4256 : row4256.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row4257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(115133/156250), (239051/125000), (1163529/625000)⟩],
    .empty⟩

theorem checked4257 : row4257.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row4258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3681929/5000000), (4666147/2500000), (4746693/2500000)⟩],
    .empty⟩

theorem checked4258 : row4258.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row4259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1886373/2500000), (18164473/10000000), (3853401/2000000)⟩],
    .empty⟩

theorem checked4259 : row4259.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row4260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1536367/2000000), (1762701/1000000), (19462263/10000000)⟩],
    .empty⟩

theorem checked4260 : row4260.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row4261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7834731/10000000), (17111707/10000000), (3926043/2000000)⟩],
    .empty⟩

theorem checked4261 : row4261.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row4262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7967199/10000000), (2074519/1250000), (3948449/2000000)⟩],
    .empty⟩

theorem checked4262 : row4262.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row4263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8146983/10000000), (4059357/2500000), (20005953/10000000)⟩],
    .empty⟩

theorem checked4263 : row4263.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row4264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4166501/5000000), (15967237/10000000), (10189737/5000000)⟩],
    .empty⟩

theorem checked4264 : row4264.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row4265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8499719/10000000), (7835751/5000000), (20704009/10000000)⟩],
    .empty⟩

theorem checked4265 : row4265.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row4266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4322763/5000000), (7675741/5000000), (5244707/2500000)⟩],
    .empty⟩

theorem checked4266 : row4266.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row4267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8738029/10000000), (14980341/10000000), (5294733/2500000)⟩,
     ⟨(4722569/10000000), (7829473/10000000), (703327/625000)⟩],
    .empty⟩

theorem checked4267 : row4267.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row4268 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(441917/500000), (3657057/2500000), (10676493/5000000)⟩],
    .empty⟩

theorem checked4268 : row4268.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row4269 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4403487/5000000), (14226551/10000000), (2661633/1250000)⟩],
    .empty⟩

theorem checked4269 : row4269.check Seed.band09.val.rho (Seed.band09.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed304 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4256, checked4256⟩
  | ⟨1, _⟩ => ⟨row4257, checked4257⟩
  | ⟨2, _⟩ => ⟨row4258, checked4258⟩
  | ⟨3, _⟩ => ⟨row4259, checked4259⟩
  | ⟨4, _⟩ => ⟨row4260, checked4260⟩
  | ⟨5, _⟩ => ⟨row4261, checked4261⟩
  | ⟨6, _⟩ => ⟨row4262, checked4262⟩
  | ⟨7, _⟩ => ⟨row4263, checked4263⟩
  | ⟨8, _⟩ => ⟨row4264, checked4264⟩
  | ⟨9, _⟩ => ⟨row4265, checked4265⟩
  | ⟨10, _⟩ => ⟨row4266, checked4266⟩
  | ⟨11, _⟩ => ⟨row4267, checked4267⟩
  | ⟨12, _⟩ => ⟨row4268, checked4268⟩
  | ⟨13, _⟩ => ⟨row4269, checked4269⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
