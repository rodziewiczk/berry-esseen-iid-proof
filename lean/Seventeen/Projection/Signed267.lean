module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4910113/5000000), (19654731/10000000), (24845033/10000000)⟩],
    .empty⟩

theorem checked3738 : row3738.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(99413/100000), (9588527/5000000), (24892093/10000000)⟩],
    .empty⟩

theorem checked3739 : row3739.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10043499/10000000), (4665443/2500000), (24890929/10000000)⟩],
    .empty⟩

theorem checked3740 : row3740.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10125953/10000000), (18142019/10000000), (24843713/10000000)⟩],
    .empty⟩

theorem checked3741 : row3741.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10156133/10000000), (17589079/10000000), (24727081/10000000)⟩],
    .empty⟩

theorem checked3742 : row3742.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10197457/10000000), (4265807/2500000), (4918887/2000000)⟩],
    .empty⟩

theorem checked3743 : row3743.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(636779/625000), (8254217/5000000), (24398983/10000000)⟩],
    .empty⟩

theorem checked3744 : row3744.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10158763/10000000), (398827/250000), (24166271/10000000)⟩],
    .empty⟩

theorem checked3745 : row3745.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2526613/2500000), (15401341/10000000), (597413/250000)⟩],
    .empty⟩

theorem checked3746 : row3746.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5018007/5000000), (3716641/2500000), (23594707/10000000)⟩],
    .empty⟩

theorem checked3747 : row3747.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9943987/10000000), (14331491/10000000), (23259499/10000000)⟩],
    .empty⟩

theorem checked3748 : row3748.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9834727/10000000), (6900181/5000000), (1144771/500000)⟩],
    .empty⟩

theorem checked3749 : row3749.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1939011/2000000), (13269791/10000000), (11247119/5000000)⟩],
    .empty⟩

theorem checked3750 : row3750.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(295463/312500), (6441111/5000000), (10988709/5000000)⟩],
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

end Sharp.Seventeen.Projection
