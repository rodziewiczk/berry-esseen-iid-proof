module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6646261/5000000), (21160023/10000000), (15551949/5000000)⟩],
    .empty⟩

theorem checked4606 : row4606.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6688203/5000000), (1285347/625000), (7733377/2500000)⟩],
    .empty⟩

theorem checked4607 : row4607.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13463791/10000000), (4998521/2500000), (307357/100000)⟩],
    .empty⟩

theorem checked4608 : row4608.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4609 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6746191/5000000), (19391833/10000000), (30467749/10000000)⟩],
    .empty⟩

theorem checked4609 : row4609.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4610 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6745853/5000000), (9393101/5000000), (6030887/2000000)⟩],
    .empty⟩

theorem checked4610 : row4610.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4611 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6729527/5000000), (2271971/1250000), (14898193/5000000)⟩],
    .empty⟩

theorem checked4611 : row4611.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13400893/10000000), (17566909/10000000), (14700219/5000000)⟩],
    .empty⟩

theorem checked4612 : row4612.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13284097/10000000), (16934379/10000000), (14472711/5000000)⟩],
    .empty⟩

theorem checked4613 : row4613.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1646429/1250000), (817369/500000), (28476947/10000000)⟩],
    .empty⟩

theorem checked4614 : row4614.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3250743/2500000), (15736987/10000000), (27954769/10000000)⟩],
    .empty⟩

theorem checked4615 : row4615.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3202677/2500000), (15130077/10000000), (13701199/5000000)⟩],
    .empty⟩

theorem checked4616 : row4616.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12595931/10000000), (14527747/10000000), (26821761/10000000)⟩],
    .empty⟩

theorem checked4617 : row4617.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12360059/10000000), (2786219/2000000), (2621471/1000000)⟩],
    .empty⟩

theorem checked4618 : row4618.check Seed.band10.val.rho (Seed.band10.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2351519/2000000), (13320049/10000000), (12477191/5000000)⟩],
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

end Sharp.Eighteen.Projection
