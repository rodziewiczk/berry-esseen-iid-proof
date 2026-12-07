module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3023121/5000000), (9166087/5000000), (15724219/10000000)⟩],
    .empty⟩

theorem checked3374 : row3374.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3023291/5000000), (18152087/10000000), (16058107/10000000)⟩],
    .empty⟩

theorem checked3375 : row3375.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2985821/5000000), (17737911/10000000), (4088307/2500000)⟩],
    .empty⟩

theorem checked3376 : row3376.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1472919/2500000), (17315541/10000000), (16607237/10000000)⟩],
    .empty⟩

theorem checked3377 : row3377.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5783793/10000000), (3372253/2000000), (8398021/5000000)⟩],
    .empty⟩

theorem checked3378 : row3378.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1461329/2500000), (658141/400000), (16988333/10000000)⟩],
    .empty⟩

theorem checked3379 : row3379.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1496741/2500000), (810503/500000), (17333357/10000000)⟩],
    .empty⟩

theorem checked3380 : row3380.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1538087/2500000), (16025703/10000000), (17729763/10000000)⟩],
    .empty⟩

theorem checked3381 : row3381.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6284469/10000000), (157963/100000), (1806769/1000000)⟩],
    .empty⟩

theorem checked3382 : row3382.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1281389/2000000), (7774193/5000000), (18371411/10000000)⟩],
    .empty⟩

theorem checked3383 : row3383.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6518761/10000000), (3056543/2000000), (18640279/10000000)⟩],
    .empty⟩

theorem checked3384 : row3384.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1654759/2500000), (15000111/10000000), (18873771/10000000)⟩,
     ⟨(773713/2000000), (977203/1250000), (10247671/10000000)⟩],
    .empty⟩

theorem checked3385 : row3385.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3386 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6707027/10000000), (588059/400000), (762859/400000)⟩],
    .empty⟩

theorem checked3386 : row3386.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3387 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3357159/5000000), (14361047/10000000), (298329/156250)⟩],
    .empty⟩

theorem checked3387 : row3387.check Seed.band07.val.rho (Seed.band07.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed241 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3374, checked3374⟩
  | ⟨1, _⟩ => ⟨row3375, checked3375⟩
  | ⟨2, _⟩ => ⟨row3376, checked3376⟩
  | ⟨3, _⟩ => ⟨row3377, checked3377⟩
  | ⟨4, _⟩ => ⟨row3378, checked3378⟩
  | ⟨5, _⟩ => ⟨row3379, checked3379⟩
  | ⟨6, _⟩ => ⟨row3380, checked3380⟩
  | ⟨7, _⟩ => ⟨row3381, checked3381⟩
  | ⟨8, _⟩ => ⟨row3382, checked3382⟩
  | ⟨9, _⟩ => ⟨row3383, checked3383⟩
  | ⟨10, _⟩ => ⟨row3384, checked3384⟩
  | ⟨11, _⟩ => ⟨row3385, checked3385⟩
  | ⟨12, _⟩ => ⟨row3386, checked3386⟩
  | ⟨13, _⟩ => ⟨row3387, checked3387⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
