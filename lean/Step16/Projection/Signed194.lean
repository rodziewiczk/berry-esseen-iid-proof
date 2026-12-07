module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15292597/10000000), (17013259/10000000), (34631401/10000000)⟩],
    .empty⟩

theorem checked2716 : row2716.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row2717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15234573/10000000), (843833/500000), (34397557/10000000)⟩],
    .empty⟩

theorem checked2717 : row2717.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row2718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7599761/5000000), (8343393/5000000), (2136127/625000)⟩],
    .empty⟩

theorem checked2718 : row2718.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row2719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3778647/2500000), (16455841/10000000), (16960171/5000000)⟩],
    .empty⟩

theorem checked2719 : row2719.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row2720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15045029/10000000), (8124569/5000000), (33671659/10000000)⟩],
    .empty⟩

theorem checked2720 : row2720.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row2721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14998149/10000000), (16067451/10000000), (33437237/10000000)⟩],
    .empty⟩

theorem checked2721 : row2721.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row2722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3725851/2500000), (15848107/10000000), (16583251/5000000)⟩],
    .empty⟩

theorem checked2722 : row2722.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row2723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14822953/10000000), (15644711/10000000), (4113019/1250000)⟩],
    .empty⟩

theorem checked2723 : row2723.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row2724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3684777/2500000), (772099/500000), (32637557/10000000)⟩],
    .empty⟩

theorem checked2724 : row2724.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row2725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(29271/20000), (475809/312500), (32355063/10000000)⟩],
    .empty⟩

theorem checked2725 : row2725.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row2726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7285221/5000000), (94039/62500), (32098447/10000000)⟩],
    .empty⟩

theorem checked2726 : row2726.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row2727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7238339/5000000), (14845523/10000000), (31819651/10000000)⟩],
    .empty⟩

theorem checked2727 : row2727.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row2728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7134319/5000000), (14632789/10000000), (31336407/10000000)⟩],
    .empty⟩

theorem checked2728 : row2728.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row2729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7006719/5000000), (3608449/2500000), (30739161/10000000)⟩],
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

end Sharp.Step16.Projection
