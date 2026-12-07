module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4634 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3034489/2500000), (21292987/10000000), (27645227/10000000)⟩],
    .empty⟩

theorem checked4634 : row4634.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4635 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3079543/2500000), (20699041/10000000), (1730143/625000)⟩],
    .empty⟩

theorem checked4635 : row4635.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4636 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12469223/10000000), (10048571/5000000), (13828123/5000000)⟩],
    .empty⟩

theorem checked4636 : row4636.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4637 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3147453/2500000), (243609/125000), (1378529/500000)⟩],
    .empty⟩

theorem checked4637 : row4637.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4638 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12645981/10000000), (18847733/10000000), (3425683/1250000)⟩],
    .empty⟩

theorem checked4638 : row4638.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4639 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12703453/10000000), (9115269/5000000), (27210831/10000000)⟩],
    .empty⟩

theorem checked4639 : row4639.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4640 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6348087/5000000), (1098991/625000), (841993/312500)⟩],
    .empty⟩

theorem checked4640 : row4640.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4641 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6326817/5000000), (4233323/2500000), (3328469/1250000)⟩],
    .empty⟩

theorem checked4641 : row4641.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4642 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1572991/1250000), (1629447/1000000), (13135329/5000000)⟩],
    .empty⟩

theorem checked4642 : row4642.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4643 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6224363/5000000), (3910549/2500000), (25848873/10000000)⟩],
    .empty⟩

theorem checked4643 : row4643.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4644 : ProjectionRecord :=
  ⟨.defect,
    [⟨(192497/156250), (15020451/10000000), (25412387/10000000)⟩],
    .empty⟩

theorem checked4644 : row4644.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4645 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12128761/10000000), (898667/625000), (24917061/10000000)⟩],
    .empty⟩

theorem checked4645 : row4645.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4646 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5999079/5000000), (13843781/10000000), (6137609/2500000)⟩],
    .empty⟩

theorem checked4646 : row4646.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4647 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11676807/10000000), (3355419/2500000), (4801087/2000000)⟩],
    .empty⟩

theorem checked4647 : row4647.check Seed.band10.val.rho (Seed.band10.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed331 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4634, checked4634⟩
  | ⟨1, _⟩ => ⟨row4635, checked4635⟩
  | ⟨2, _⟩ => ⟨row4636, checked4636⟩
  | ⟨3, _⟩ => ⟨row4637, checked4637⟩
  | ⟨4, _⟩ => ⟨row4638, checked4638⟩
  | ⟨5, _⟩ => ⟨row4639, checked4639⟩
  | ⟨6, _⟩ => ⟨row4640, checked4640⟩
  | ⟨7, _⟩ => ⟨row4641, checked4641⟩
  | ⟨8, _⟩ => ⟨row4642, checked4642⟩
  | ⟨9, _⟩ => ⟨row4643, checked4643⟩
  | ⟨10, _⟩ => ⟨row4644, checked4644⟩
  | ⟨11, _⟩ => ⟨row4645, checked4645⟩
  | ⟨12, _⟩ => ⟨row4646, checked4646⟩
  | ⟨13, _⟩ => ⟨row4647, checked4647⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
