module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row966 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1869683/2500000), (7382357/5000000), (5332883/2500000)⟩],
    .empty⟩

theorem checked966 : row966.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row967 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7486039/10000000), (459037/312500), (21301287/10000000)⟩],
    .empty⟩

theorem checked967 : row967.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row968 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7491813/10000000), (14531659/10000000), (10633407/5000000)⟩],
    .empty⟩

theorem checked968 : row968.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row969 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7459991/10000000), (7166893/5000000), (21192739/10000000)⟩],
    .empty⟩

theorem checked969 : row969.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row970 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7462673/10000000), (3544201/2500000), (10575051/5000000)⟩],
    .empty⟩

theorem checked970 : row970.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row971 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7463801/10000000), (1402011/1000000), (4220683/2000000)⟩],
    .empty⟩

theorem checked971 : row971.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row972 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1865843/2500000), (13863727/10000000), (10526369/5000000)⟩],
    .empty⟩

theorem checked972 : row972.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row973 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7436133/10000000), (6839639/5000000), (1310847/625000)⟩],
    .empty⟩

theorem checked973 : row973.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row974 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3716293/5000000), (6761807/5000000), (20915141/10000000)⟩,
     ⟨(1055503/2000000), (4380089/5000000), (12693567/10000000)⟩],
    .empty⟩

theorem checked974 : row974.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row975 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1856871/2500000), (3342083/2500000), (10426459/5000000)⟩,
     ⟨(2634759/5000000), (8665429/10000000), (791193/625000)⟩],
    .empty⟩

theorem checked975 : row975.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row976 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7386421/10000000), (6590631/5000000), (20753627/10000000)⟩,
     ⟨(1314449/2500000), (8566051/10000000), (2522489/2000000)⟩],
    .empty⟩

theorem checked976 : row976.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row977 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7378219/10000000), (3258281/2500000), (161594/78125)⟩,
     ⟨(2624117/5000000), (1058893/1250000), (6286429/5000000)⟩],
    .empty⟩

theorem checked977 : row977.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row978 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3683557/5000000), (1610667/1250000), (206069/100000)⟩,
     ⟨(5237171/10000000), (8375997/10000000), (12527893/10000000)⟩],
    .empty⟩

theorem checked978 : row978.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row979 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3633753/5000000), (12711211/10000000), (20323507/10000000)⟩,
     ⟨(2594519/5000000), (4134003/5000000), (15427/12500)⟩],
    .empty⟩

theorem checked979 : row979.check Seed.band02.val.rho (Seed.band02.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed069 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row966, checked966⟩
  | ⟨1, _⟩ => ⟨row967, checked967⟩
  | ⟨2, _⟩ => ⟨row968, checked968⟩
  | ⟨3, _⟩ => ⟨row969, checked969⟩
  | ⟨4, _⟩ => ⟨row970, checked970⟩
  | ⟨5, _⟩ => ⟨row971, checked971⟩
  | ⟨6, _⟩ => ⟨row972, checked972⟩
  | ⟨7, _⟩ => ⟨row973, checked973⟩
  | ⟨8, _⟩ => ⟨row974, checked974⟩
  | ⟨9, _⟩ => ⟨row975, checked975⟩
  | ⟨10, _⟩ => ⟨row976, checked976⟩
  | ⟨11, _⟩ => ⟨row977, checked977⟩
  | ⟨12, _⟩ => ⟨row978, checked978⟩
  | ⟨13, _⟩ => ⟨row979, checked979⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
