module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1746381/2000000), (20016771/10000000), (638249/312500)⟩],
    .empty⟩

theorem checked4690 : row4690.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4494571/5000000), (19835327/10000000), (5200937/2500000)⟩],
    .empty⟩

theorem checked4691 : row4691.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2307611/2500000), (19302717/10000000), (2111069/1000000)⟩],
    .empty⟩

theorem checked4692 : row4692.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9456191/10000000), (18761421/10000000), (333601/156250)⟩],
    .empty⟩

theorem checked4693 : row4693.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1202161/1250000), (18175989/10000000), (21491249/10000000)⟩],
    .empty⟩

theorem checked4694 : row4694.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9789039/10000000), (17611261/10000000), (21594749/10000000)⟩],
    .empty⟩

theorem checked4695 : row4695.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9895671/10000000), (680363/400000), (540229/250000)⟩],
    .empty⟩

theorem checked4696 : row4696.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9974067/10000000), (8205177/5000000), (673943/312500)⟩],
    .empty⟩

theorem checked4697 : row4697.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2028683/2000000), (800083/500000), (21725989/10000000)⟩],
    .empty⟩

theorem checked4698 : row4698.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5141391/5000000), (156517/100000), (21989927/10000000)⟩],
    .empty⟩

theorem checked4699 : row4699.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10429773/10000000), (15310089/10000000), (4444483/2000000)⟩],
    .empty⟩

theorem checked4700 : row4700.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10505129/10000000), (7458651/5000000), (22368987/10000000)⟩,
     ⟨(5626657/10000000), (7983829/10000000), (3011107/2500000)⟩],
    .empty⟩

theorem checked4701 : row4701.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4702 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10553709/10000000), (7252643/5000000), (22461027/10000000)⟩],
    .empty⟩

theorem checked4702 : row4702.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4703 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(10273113/10000000), (14040337/10000000), (21988903/10000000)⟩],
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

end Sharp.Step16.Projection
