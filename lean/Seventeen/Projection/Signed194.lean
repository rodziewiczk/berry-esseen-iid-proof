module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2716 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14250513/10000000), (168889/100000), (34528701/10000000)⟩],
    .empty⟩

theorem checked2716 : row2716.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row2717 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1774673/1250000), (16754353/10000000), (2143527/625000)⟩],
    .empty⟩

theorem checked2717 : row2717.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row2718 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2832829/2000000), (8282519/5000000), (34077209/10000000)⟩],
    .empty⟩

theorem checked2718 : row2718.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row2719 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1408631/1000000), (2042429/1250000), (4227683/1250000)⟩],
    .empty⟩

theorem checked2719 : row2719.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row2720 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14022313/10000000), (16136453/10000000), (8393569/2500000)⟩],
    .empty⟩

theorem checked2720 : row2720.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row2721 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13977971/10000000), (199441/125000), (8335029/2500000)⟩],
    .empty⟩

theorem checked2721 : row2721.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row2722 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6945469/5000000), (1573837/1000000), (3307129/1000000)⟩],
    .empty⟩

theorem checked2722 : row2722.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row2723 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3454171/2500000), (15536871/10000000), (16405183/5000000)⟩],
    .empty⟩

theorem checked2723 : row2723.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row2724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3434807/2500000), (766801/500000), (32545171/10000000)⟩],
    .empty⟩

theorem checked2724 : row2724.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row2725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13643867/10000000), (3780587/2500000), (1613227/500000)⟩],
    .empty⟩

theorem checked2725 : row2725.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row2726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3395619/2500000), (3735803/2500000), (32008127/10000000)⟩],
    .empty⟩

theorem checked2726 : row2726.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row2727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6747841/5000000), (14744339/10000000), (1983167/625000)⟩],
    .empty⟩

theorem checked2727 : row2727.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row2728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13302191/10000000), (7267011/5000000), (15624497/5000000)⟩],
    .empty⟩

theorem checked2728 : row2728.check Seed.band06.val.rho (Seed.band06.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row2729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6531831/5000000), (7168419/5000000), (3831577/1250000)⟩],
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

end Sharp.Seventeen.Projection
