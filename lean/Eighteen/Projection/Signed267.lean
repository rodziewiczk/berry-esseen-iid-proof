module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4567033/5000000), (19516109/10000000), (24719063/10000000)⟩],
    .empty⟩

theorem checked3738 : row3738.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2312033/2500000), (3807843/2000000), (12384093/5000000)⟩],
    .empty⟩

theorem checked3739 : row3739.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4672189/5000000), (18524611/10000000), (24768931/10000000)⟩],
    .empty⟩

theorem checked3740 : row3740.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(942199/1000000), (18005509/10000000), (24723481/10000000)⟩],
    .empty⟩

theorem checked3741 : row3741.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9452439/10000000), (436377/250000), (4922031/2000000)⟩],
    .empty⟩

theorem checked3742 : row3742.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4745629/5000000), (8464921/5000000), (24478991/10000000)⟩],
    .empty⟩

theorem checked3743 : row3743.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9484317/10000000), (8188549/5000000), (24286177/10000000)⟩],
    .empty⟩

theorem checked3744 : row3744.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9457839/10000000), (494493/312500), (6013989/2500000)⟩],
    .empty⟩

theorem checked3745 : row3745.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4705223/5000000), (3819741/2500000), (11894443/5000000)⟩],
    .empty⟩

theorem checked3746 : row3746.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4672777/5000000), (3686543/2500000), (1468081/625000)⟩],
    .empty⟩

theorem checked3747 : row3747.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1852137/2000000), (7106721/5000000), (23156491/10000000)⟩],
    .empty⟩

theorem checked3748 : row3748.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2289799/2500000), (3421081/2500000), (22794399/10000000)⟩],
    .empty⟩

theorem checked3749 : row3749.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9030871/10000000), (6578731/5000000), (22396537/10000000)⟩],
    .empty⟩

theorem checked3750 : row3750.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8807557/10000000), (255459/200000), (21881591/10000000)⟩],
    .empty⟩

theorem checked3751 : row3751.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed267 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3738, checked3738⟩
  | ⟨1, _⟩ => ⟨row3739, checked3739⟩
  | ⟨2, _⟩ => ⟨row3740, checked3740⟩
  | ⟨3, _⟩ => ⟨row3741, checked3741⟩
  | ⟨4, _⟩ => ⟨row3742, checked3742⟩
  | ⟨5, _⟩ => ⟨row3743, checked3743⟩
  | ⟨6, _⟩ => ⟨row3744, checked3744⟩
  | ⟨7, _⟩ => ⟨row3745, checked3745⟩
  | ⟨8, _⟩ => ⟨row3746, checked3746⟩
  | ⟨9, _⟩ => ⟨row3747, checked3747⟩
  | ⟨10, _⟩ => ⟨row3748, checked3748⟩
  | ⟨11, _⟩ => ⟨row3749, checked3749⟩
  | ⟨12, _⟩ => ⟨row3750, checked3750⟩
  | ⟨13, _⟩ => ⟨row3751, checked3751⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
