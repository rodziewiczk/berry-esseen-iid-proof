module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1970699/2000000), (20267543/10000000), (1437503/625000)⟩],
    .empty⟩

theorem checked4214 : row4214.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2007799/2000000), (19788067/10000000), (23195011/10000000)⟩],
    .empty⟩

theorem checked4215 : row4215.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5119861/5000000), (19257737/10000000), (934247/400000)⟩],
    .empty⟩

theorem checked4216 : row4216.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10382609/10000000), (9345099/5000000), (23431223/10000000)⟩],
    .empty⟩

theorem checked4217 : row4217.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10501359/10000000), (18116499/10000000), (187603/80000)⟩],
    .empty⟩

theorem checked4218 : row4218.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(662167/625000), (3507571/2000000), (23416173/10000000)⟩],
    .empty⟩

theorem checked4219 : row4219.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10661637/10000000), (1695547/1000000), (23331143/10000000)⟩],
    .empty⟩

theorem checked4220 : row4220.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10666263/10000000), (4085279/2500000), (11586311/5000000)⟩],
    .empty⟩

theorem checked4221 : row4221.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5339589/5000000), (787743/500000), (4598721/2000000)⟩],
    .empty⟩

theorem checked4222 : row4222.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5313163/5000000), (7577273/5000000), (22744181/10000000)⟩],
    .empty⟩

theorem checked4223 : row4223.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10648057/10000000), (14696361/10000000), (22648969/10000000)⟩],
    .empty⟩

theorem checked4224 : row4224.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10697931/10000000), (14339647/10000000), (4548577/2000000)⟩,
     ⟨(3052533/5000000), (8254027/10000000), (12759491/10000000)⟩],
    .empty⟩

theorem checked4225 : row4225.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4226 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1068449/1000000), (870937/625000), (5690709/2500000)⟩],
    .empty⟩

theorem checked4226 : row4226.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4227 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10523371/10000000), (3385649/2500000), (11232609/5000000)⟩],
    .empty⟩

theorem checked4227 : row4227.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed301 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4214, checked4214⟩
  | ⟨1, _⟩ => ⟨row4215, checked4215⟩
  | ⟨2, _⟩ => ⟨row4216, checked4216⟩
  | ⟨3, _⟩ => ⟨row4217, checked4217⟩
  | ⟨4, _⟩ => ⟨row4218, checked4218⟩
  | ⟨5, _⟩ => ⟨row4219, checked4219⟩
  | ⟨6, _⟩ => ⟨row4220, checked4220⟩
  | ⟨7, _⟩ => ⟨row4221, checked4221⟩
  | ⟨8, _⟩ => ⟨row4222, checked4222⟩
  | ⟨9, _⟩ => ⟨row4223, checked4223⟩
  | ⟨10, _⟩ => ⟨row4224, checked4224⟩
  | ⟨11, _⟩ => ⟨row4225, checked4225⟩
  | ⟨12, _⟩ => ⟨row4226, checked4226⟩
  | ⟨13, _⟩ => ⟨row4227, checked4227⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
