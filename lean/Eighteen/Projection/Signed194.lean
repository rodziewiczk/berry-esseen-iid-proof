module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1334641/1000000), (16784963/10000000), (3444287/1000000)⟩],
    .empty⟩

theorem checked2716 : row2716.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row2717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6648439/5000000), (16651621/10000000), (6842301/2000000)⟩],
    .empty⟩

theorem checked2717 : row2717.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row2718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13265277/10000000), (16462781/10000000), (16996269/5000000)⟩],
    .empty⟩

theorem checked2718 : row2718.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row2719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2638801/2000000), (16243779/10000000), (1054341/312500)⟩],
    .empty⟩

theorem checked2719 : row2719.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row2720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13134729/10000000), (2005307/1250000), (33492997/10000000)⟩],
    .empty⟩

theorem checked2720 : row2720.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row2721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3273167/2500000), (7930859/5000000), (16629529/5000000)⟩],
    .empty⟩

theorem checked2721 : row2721.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row2722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13012211/10000000), (15646927/10000000), (32991889/10000000)⟩],
    .empty⟩

theorem checked2722 : row2722.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row2723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6471621/5000000), (1930881/1250000), (32732179/10000000)⟩],
    .empty⟩

theorem checked2723 : row2723.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row2724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12871243/10000000), (15247801/10000000), (16234087/5000000)⟩],
    .empty⟩

theorem checked2724 : row2724.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row2725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2556587/2000000), (3759059/2500000), (8047291/2500000)⟩],
    .empty⟩

theorem checked2725 : row2725.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row2726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(636241/500000), (7428767/5000000), (1277317/400000)⟩],
    .empty⟩

theorem checked2726 : row2726.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row2727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6322001/5000000), (1832529/1250000), (3165661/1000000)⟩],
    .empty⟩

theorem checked2727 : row2727.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row2728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6231573/5000000), (14452021/10000000), (7794077/2500000)⟩],
    .empty⟩

theorem checked2728 : row2728.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row2729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12239191/10000000), (14256377/10000000), (30580677/10000000)⟩],
    .empty⟩

theorem checked2729 : row2729.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed194 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2716, checked2716⟩
  | ⟨1, _⟩ => ⟨row2717, checked2717⟩
  | ⟨2, _⟩ => ⟨row2718, checked2718⟩
  | ⟨3, _⟩ => ⟨row2719, checked2719⟩
  | ⟨4, _⟩ => ⟨row2720, checked2720⟩
  | ⟨5, _⟩ => ⟨row2721, checked2721⟩
  | ⟨6, _⟩ => ⟨row2722, checked2722⟩
  | ⟨7, _⟩ => ⟨row2723, checked2723⟩
  | ⟨8, _⟩ => ⟨row2724, checked2724⟩
  | ⟨9, _⟩ => ⟨row2725, checked2725⟩
  | ⟨10, _⟩ => ⟨row2726, checked2726⟩
  | ⟨11, _⟩ => ⟨row2727, checked2727⟩
  | ⟨12, _⟩ => ⟨row2728, checked2728⟩
  | ⟨13, _⟩ => ⟨row2729, checked2729⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
