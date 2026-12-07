module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4074 : ProjectionRecord :=
  ⟨.defect,
    [⟨(163001/80000), (19418791/10000000), (1998457/500000)⟩],
    .empty⟩

theorem checked4074 : row4074.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row4075 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20266337/10000000), (9543181/5000000), (247011/62500)⟩],
    .empty⟩

theorem checked4075 : row4075.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row4076 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5036491/2500000), (9368101/5000000), (39064461/10000000)⟩],
    .empty⟩

theorem checked4076 : row4076.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row4077 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20010973/10000000), (18384123/10000000), (19297833/5000000)⟩],
    .empty⟩

theorem checked4077 : row4077.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row4078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19831651/10000000), (1800707/1000000), (38097669/10000000)⟩],
    .empty⟩

theorem checked4078 : row4078.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row4079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(157431/80000), (2208303/1250000), (37613547/10000000)⟩],
    .empty⟩

theorem checked4079 : row4079.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row4080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2435031/1250000), (8653093/5000000), (7419951/2000000)⟩],
    .empty⟩

theorem checked4080 : row4080.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row4081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19307829/10000000), (678951/400000), (36599883/10000000)⟩],
    .empty⟩

theorem checked4081 : row4081.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row4082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9545713/5000000), (8308583/5000000), (281811/78125)⟩],
    .empty⟩

theorem checked4082 : row4082.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row4083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18900981/10000000), (16287743/10000000), (7111543/2000000)⟩],
    .empty⟩

theorem checked4083 : row4083.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row4084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1866843/1000000), (15935441/10000000), (8754197/2500000)⟩],
    .empty⟩

theorem checked4084 : row4084.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row4085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18428809/10000000), (3896463/2500000), (430877/125000)⟩],
    .empty⟩

theorem checked4085 : row4085.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row4086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4505977/2500000), (7631191/5000000), (16812249/5000000)⟩],
    .empty⟩

theorem checked4086 : row4086.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row4087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17429477/10000000), (3729519/2500000), (324931/100000)⟩],
    .empty⟩

theorem checked4087 : row4087.check Seed.band09.val.rho (Seed.band09.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed291 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4074, checked4074⟩
  | ⟨1, _⟩ => ⟨row4075, checked4075⟩
  | ⟨2, _⟩ => ⟨row4076, checked4076⟩
  | ⟨3, _⟩ => ⟨row4077, checked4077⟩
  | ⟨4, _⟩ => ⟨row4078, checked4078⟩
  | ⟨5, _⟩ => ⟨row4079, checked4079⟩
  | ⟨6, _⟩ => ⟨row4080, checked4080⟩
  | ⟨7, _⟩ => ⟨row4081, checked4081⟩
  | ⟨8, _⟩ => ⟨row4082, checked4082⟩
  | ⟨9, _⟩ => ⟨row4083, checked4083⟩
  | ⟨10, _⟩ => ⟨row4084, checked4084⟩
  | ⟨11, _⟩ => ⟨row4085, checked4085⟩
  | ⟨12, _⟩ => ⟨row4086, checked4086⟩
  | ⟨13, _⟩ => ⟨row4087, checked4087⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
