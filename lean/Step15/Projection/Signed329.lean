module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3369023/2000000), (35051/16000), (15868007/5000000)⟩],
    .empty⟩

theorem checked4606 : row4606.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16937399/10000000), (2660763/1250000), (788539/250000)⟩],
    .empty⟩

theorem checked4607 : row4607.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(106491/62500), (1293277/625000), (31323499/10000000)⟩],
    .empty⟩

theorem checked4608 : row4608.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4263351/2500000), (100297/50000), (3102811/1000000)⟩],
    .empty⟩

theorem checked4609 : row4609.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3407961/2000000), (9714641/5000000), (6138569/2000000)⟩],
    .empty⟩

theorem checked4610 : row4610.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4247833/2500000), (2349791/1250000), (15158167/5000000)⟩],
    .empty⟩

theorem checked4611 : row4611.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8429911/5000000), (3626701/2000000), (14936621/5000000)⟩],
    .empty⟩

theorem checked4612 : row4612.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3347649/2000000), (8750187/5000000), (1838673/625000)⟩,
     ⟨(5361261/5000000), (5781647/5000000), (18419489/10000000)⟩],
    .empty⟩

theorem checked4613 : row4613.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16548587/10000000), (16850361/10000000), (28910033/10000000)⟩,
     ⟨(663171/625000), (11133319/10000000), (2256143/1250000)⟩],
    .empty⟩

theorem checked4614 : row4614.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16323543/10000000), (16216167/10000000), (5673419/2000000)⟩,
     ⟨(5237617/5000000), (10717529/10000000), (17643193/10000000)⟩],
    .empty⟩

theorem checked4615 : row4615.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8035137/5000000), (15586507/10000000), (27795161/10000000)⟩,
     ⟨(5159803/5000000), (2575393/2500000), (134421/78125)⟩],
    .empty⟩

theorem checked4616 : row4616.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15790337/10000000), (14962401/10000000), (3399511/1250000)⟩,
     ⟨(507253/500000), (1235861/1250000), (2092303/1250000)⟩],
    .empty⟩

theorem checked4617 : row4617.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7742723/5000000), (14344879/10000000), (1660729/625000)⟩,
     ⟨(9953069/10000000), (9474873/10000000), (8120971/5000000)⟩],
    .empty⟩

theorem checked4618 : row4618.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4619 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(46053/31250), (13709589/10000000), (25304107/10000000)⟩],
    .empty⟩

theorem checked4619 : row4619.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed329 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4606, checked4606⟩
  | ⟨1, _⟩ => ⟨row4607, checked4607⟩
  | ⟨2, _⟩ => ⟨row4608, checked4608⟩
  | ⟨3, _⟩ => ⟨row4609, checked4609⟩
  | ⟨4, _⟩ => ⟨row4610, checked4610⟩
  | ⟨5, _⟩ => ⟨row4611, checked4611⟩
  | ⟨6, _⟩ => ⟨row4612, checked4612⟩
  | ⟨7, _⟩ => ⟨row4613, checked4613⟩
  | ⟨8, _⟩ => ⟨row4614, checked4614⟩
  | ⟨9, _⟩ => ⟨row4615, checked4615⟩
  | ⟨10, _⟩ => ⟨row4616, checked4616⟩
  | ⟨11, _⟩ => ⟨row4617, checked4617⟩
  | ⟨12, _⟩ => ⟨row4618, checked4618⟩
  | ⟨13, _⟩ => ⟨row4619, checked4619⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
