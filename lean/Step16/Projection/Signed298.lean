module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4172 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12835237/10000000), (20691207/10000000), (7021529/2500000)⟩],
    .empty⟩

theorem checked4172 : row4172.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4173 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12972029/10000000), (2518583/1250000), (1121791/400000)⟩],
    .empty⟩

theorem checked4173 : row4173.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4174 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2616451/2000000), (19600263/10000000), (27952103/10000000)⟩],
    .empty⟩

theorem checked4174 : row4174.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4175 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3281361/2500000), (19014771/10000000), (5556681/2000000)⟩],
    .empty⟩

theorem checked4175 : row4175.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4176 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2636153/2000000), (1845809/1000000), (27596527/10000000)⟩],
    .empty⟩

theorem checked4176 : row4176.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4177 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13172881/10000000), (558443/312500), (273423/100000)⟩],
    .empty⟩

theorem checked4177 : row4177.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6566967/5000000), (3455619/2000000), (13522599/5000000)⟩],
    .empty⟩

theorem checked4178 : row4178.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3267917/2500000), (8344413/5000000), (26712413/10000000)⟩],
    .empty⟩

theorem checked4179 : row4179.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12982929/10000000), (8053317/5000000), (1317179/500000)⟩],
    .empty⟩

theorem checked4180 : row4180.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12831067/10000000), (1938803/1250000), (25916179/10000000)⟩],
    .empty⟩

theorem checked4181 : row4181.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12688971/10000000), (7471563/5000000), (25479563/10000000)⟩],
    .empty⟩

theorem checked4182 : row4182.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6246489/5000000), (2871101/2000000), (3124133/1250000)⟩],
    .empty⟩

theorem checked4183 : row4183.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4184 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12272449/10000000), (1721303/1250000), (24476927/10000000)⟩],
    .empty⟩

theorem checked4184 : row4184.check Seed.band09.val.rho (Seed.band09.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4185 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11785689/10000000), (13210863/10000000), (11735851/5000000)⟩],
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

end Sharp.Step16.Projection
