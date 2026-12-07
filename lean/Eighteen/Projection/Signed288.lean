module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4032 : ProjectionRecord :=
  ⟨.defect,
    [⟨(200857/100000), (17096503/10000000), (341444/78125)⟩],
    .empty⟩

theorem checked4032 : row4032.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row4033 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10017451/5000000), (8532773/5000000), (8698221/2000000)⟩],
    .empty⟩

theorem checked4033 : row4033.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row4034 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4989459/2500000), (3395297/2000000), (43259791/10000000)⟩],
    .empty⟩

theorem checked4034 : row4034.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row4035 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19879703/10000000), (4213319/2500000), (21513903/5000000)⟩],
    .empty⟩

theorem checked4035 : row4035.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4036 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1982509/1000000), (837537/500000), (21405809/5000000)⟩],
    .empty⟩

theorem checked4036 : row4036.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row4037 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9871717/5000000), (16626877/10000000), (42577367/10000000)⟩],
    .empty⟩

theorem checked4037 : row4037.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row4038 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2460797/1250000), (16524469/10000000), (2117981/500000)⟩],
    .empty⟩

theorem checked4038 : row4038.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row4039 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9801879/5000000), (16402043/10000000), (42124829/10000000)⟩],
    .empty⟩

theorem checked4039 : row4039.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row4040 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3903811/2000000), (8139509/5000000), (418887/100000)⟩],
    .empty⟩

theorem checked4040 : row4040.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row4041 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19458483/10000000), (16176901/10000000), (41668749/10000000)⟩],
    .empty⟩

theorem checked4041 : row4041.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row4042 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1937281/1000000), (16055253/10000000), (41432087/10000000)⟩],
    .empty⟩

theorem checked4042 : row4042.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row4043 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2397803/1250000), (7966973/5000000), (41009917/10000000)⟩],
    .empty⟩

theorem checked4043 : row4043.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row4044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19003811/10000000), (15832199/10000000), (20291081/5000000)⟩],
    .empty⟩

theorem checked4044 : row4044.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row4045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4699629/2500000), (3927647/2500000), (10033447/2500000)⟩],
    .empty⟩

theorem checked4045 : row4045.check Seed.band09.val.rho (Seed.band09.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed288 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4032, checked4032⟩
  | ⟨1, _⟩ => ⟨row4033, checked4033⟩
  | ⟨2, _⟩ => ⟨row4034, checked4034⟩
  | ⟨3, _⟩ => ⟨row4035, checked4035⟩
  | ⟨4, _⟩ => ⟨row4036, checked4036⟩
  | ⟨5, _⟩ => ⟨row4037, checked4037⟩
  | ⟨6, _⟩ => ⟨row4038, checked4038⟩
  | ⟨7, _⟩ => ⟨row4039, checked4039⟩
  | ⟨8, _⟩ => ⟨row4040, checked4040⟩
  | ⟨9, _⟩ => ⟨row4041, checked4041⟩
  | ⟨10, _⟩ => ⟨row4042, checked4042⟩
  | ⟨11, _⟩ => ⟨row4043, checked4043⟩
  | ⟨12, _⟩ => ⟨row4044, checked4044⟩
  | ⟨13, _⟩ => ⟨row4045, checked4045⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
