module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3738 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5785947/5000000), (2501581/1250000), (2517101/1000000)⟩],
    .empty⟩

theorem checked3738 : row3738.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row3739 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5854971/5000000), (19532913/10000000), (25212783/10000000)⟩],
    .empty⟩

theorem checked3739 : row3739.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row3740 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11826579/10000000), (9507923/5000000), (78771/31250)⟩],
    .empty⟩

theorem checked3740 : row3740.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row3741 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2384159/2000000), (18494381/10000000), (786093/312500)⟩],
    .empty⟩

theorem checked3741 : row3741.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row3742 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5974461/5000000), (17935083/10000000), (25029943/10000000)⟩],
    .empty⟩

theorem checked3742 : row3742.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row3743 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1199637/1000000), (1087977/625000), (12446749/5000000)⟩],
    .empty⟩

theorem checked3743 : row3743.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row3744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2995363/2500000), (4211937/2500000), (12345711/5000000)⟩],
    .empty⟩

theorem checked3744 : row3744.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row3745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2388599/2000000), (16287353/10000000), (24452461/10000000)⟩],
    .empty⟩

theorem checked3745 : row3745.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row3746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11877433/10000000), (15724307/10000000), (12087951/5000000)⟩],
    .empty⟩

theorem checked3746 : row3746.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row3747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5896319/5000000), (3794597/2500000), (23868527/10000000)⟩,
     ⟨(7236001/10000000), (9330793/10000000), (7081349/5000000)⟩],
    .empty⟩

theorem checked3747 : row3747.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row3748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5840981/5000000), (14637409/10000000), (23527217/10000000)⟩,
     ⟨(7151591/10000000), (8983581/10000000), (6952393/5000000)⟩],
    .empty⟩

theorem checked3748 : row3748.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row3749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11552969/10000000), (14101311/10000000), (1157909/500000)⟩,
     ⟨(7055617/10000000), (8637113/10000000), (2724137/2000000)⟩],
    .empty⟩

theorem checked3749 : row3749.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row3750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2845901/2500000), (1356149/1000000), (22748647/10000000)⟩,
     ⟨(6963277/10000000), (830877/1000000), (3330663/2500000)⟩],
    .empty⟩

theorem checked3750 : row3750.check Seed.band08.val.rho (Seed.band08.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row3751 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11100297/10000000), (1645789/1250000), (555679/250000)⟩],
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

end Sharp.Step15.Projection
