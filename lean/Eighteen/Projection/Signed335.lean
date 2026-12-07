module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(92847/125000), (9849211/5000000), (4021681/2000000)⟩],
    .empty⟩

theorem checked4690 : row4690.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(956487/1250000), (975879/500000), (20492731/10000000)⟩],
    .empty⟩

theorem checked4691 : row4691.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3930901/5000000), (3796617/2000000), (2080377/1000000)⟩],
    .empty⟩

theorem checked4692 : row4692.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(62942/78125), (18438641/10000000), (10523071/5000000)⟩],
    .empty⟩

theorem checked4693 : row4693.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(512459/625000), (3570837/2000000), (21193141/10000000)⟩],
    .empty⟩

theorem checked4694 : row4694.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2086863/2500000), (2160893/1250000), (10649683/5000000)⟩],
    .empty⟩

theorem checked4695 : row4695.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8441957/10000000), (16685689/10000000), (21319001/10000000)⟩],
    .empty⟩

theorem checked4696 : row4696.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8511443/10000000), (8043831/5000000), (85123/40000)⟩],
    .empty⟩

theorem checked4697 : row4697.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1082609/1250000), (15678747/10000000), (21444041/10000000)⟩],
    .empty⟩

theorem checked4698 : row4698.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4394047/5000000), (15334843/10000000), (21712923/10000000)⟩],
    .empty⟩

theorem checked4699 : row4699.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(356721/400000), (7498833/5000000), (1097359/500000)⟩],
    .empty⟩

theorem checked4700 : row4700.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8989837/10000000), (3651879/2500000), (22098931/10000000)⟩],
    .empty⟩

theorem checked4701 : row4701.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(70599/78125), (7098593/5000000), (22194857/10000000)⟩],
    .empty⟩

theorem checked4702 : row4702.check Seed.band10.val.rho (Seed.band10.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2199237/2500000), (1717267/1250000), (10863359/5000000)⟩],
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

end Sharp.Eighteen.Projection
