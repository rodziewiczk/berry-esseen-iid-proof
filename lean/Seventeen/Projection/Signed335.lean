module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8026149/10000000), (1984471/1000000), (10126699/5000000)⟩],
    .empty⟩

theorem checked4690 : row4690.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8265683/10000000), (983181/500000), (10317823/5000000)⟩],
    .empty⟩

theorem checked4691 : row4691.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8490183/10000000), (19130033/10000000), (20944813/10000000)⟩],
    .empty⟩

theorem checked4692 : row4692.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1739857/2000000), (9293537/5000000), (10592999/5000000)⟩],
    .empty⟩

theorem checked4693 : row4693.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8850663/10000000), (9001091/5000000), (21330127/10000000)⟩],
    .empty⟩

theorem checked4694 : row4694.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4504859/5000000), (8718123/5000000), (21435111/10000000)⟩],
    .empty⟩

theorem checked4695 : row4695.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9109921/10000000), (4208617/2500000), (21452333/10000000)⟩],
    .empty⟩

theorem checked4696 : row4696.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9183593/10000000), (8118067/5000000), (2676487/1250000)⟩],
    .empty⟩

theorem checked4697 : row4697.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9342359/10000000), (3165467/2000000), (21573583/10000000)⟩],
    .empty⟩

theorem checked4698 : row4698.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1895087/2000000), (7739043/5000000), (21840163/10000000)⟩],
    .empty⟩

theorem checked4699 : row4699.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(961337/1000000), (15141379/10000000), (11036801/5000000)⟩],
    .empty⟩

theorem checked4700 : row4700.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9687061/10000000), (59/40), (22222949/10000000)⟩],
    .empty⟩

theorem checked4701 : row4701.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4702 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4867433/5000000), (14338873/10000000), (2789633/1250000)⟩],
    .empty⟩

theorem checked4702 : row4702.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4703 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(947631/1000000), (13877063/10000000), (21847063/10000000)⟩],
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

end Sharp.Seventeen.Projection
