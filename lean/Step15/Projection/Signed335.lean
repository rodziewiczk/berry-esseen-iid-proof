module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(120963/125000), (2043723/1000000), (1299171/625000)⟩],
    .empty⟩

theorem checked4690 : row4690.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2492167/2500000), (10041227/5000000), (21185059/10000000)⟩],
    .empty⟩

theorem checked4691 : row4691.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10250023/10000000), (19556279/10000000), (2151523/1000000)⟩],
    .empty⟩

theorem checked4692 : row4692.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(328283/312500), (19013581/10000000), (10885533/5000000)⟩],
    .empty⟩

theorem checked4693 : row4693.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2685521/2500000), (9232507/5000000), (10981809/5000000)⟩],
    .empty⟩

theorem checked4694 : row4694.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(545121/500000), (558463/312500), (5514493/2500000)⟩],
    .empty⟩

theorem checked4695 : row4695.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11076073/10000000), (540661/312500), (22119631/10000000)⟩],
    .empty⟩

theorem checked4696 : row4696.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11172763/10000000), (83513/50000), (22088819/10000000)⟩],
    .empty⟩

theorem checked4697 : row4697.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5682579/5000000), (16293827/10000000), (7123/3200)⟩],
    .empty⟩

theorem checked4698 : row4698.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(288079/250000), (7971493/5000000), (225373/100000)⟩,
     ⟨(780903/1250000), (2191011/2500000), (12774227/10000000)⟩],
    .empty⟩

theorem checked4699 : row4699.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1169313/1000000), (15597153/10000000), (2848321/1250000)⟩,
     ⟨(6277093/10000000), (529813/625000), (3177337/2500000)⟩],
    .empty⟩

theorem checked4700 : row4700.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11781221/10000000), (7599051/5000000), (22948217/10000000)⟩,
     ⟨(15709/25000), (8178429/10000000), (12589173/10000000)⟩],
    .empty⟩

theorem checked4701 : row4701.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5921021/5000000), (14784801/10000000), (23057137/10000000)⟩,
     ⟨(3134371/5000000), (7874733/10000000), (6211483/5000000)⟩],
    .empty⟩

theorem checked4702 : row4702.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4703 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5815809/5000000), (14315291/10000000), (22760021/10000000)⟩],
    .empty⟩

theorem checked4703 : row4703.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed335 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4690, checked4690⟩
  | ⟨1, _⟩ => ⟨row4691, checked4691⟩
  | ⟨2, _⟩ => ⟨row4692, checked4692⟩
  | ⟨3, _⟩ => ⟨row4693, checked4693⟩
  | ⟨4, _⟩ => ⟨row4694, checked4694⟩
  | ⟨5, _⟩ => ⟨row4695, checked4695⟩
  | ⟨6, _⟩ => ⟨row4696, checked4696⟩
  | ⟨7, _⟩ => ⟨row4697, checked4697⟩
  | ⟨8, _⟩ => ⟨row4698, checked4698⟩
  | ⟨9, _⟩ => ⟨row4699, checked4699⟩
  | ⟨10, _⟩ => ⟨row4700, checked4700⟩
  | ⟨11, _⟩ => ⟨row4701, checked4701⟩
  | ⟨12, _⟩ => ⟨row4702, checked4702⟩
  | ⟨13, _⟩ => ⟨row4703, checked4703⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
