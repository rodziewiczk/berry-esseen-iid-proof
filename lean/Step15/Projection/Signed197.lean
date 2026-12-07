module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7050449/5000000), (9059911/5000000), (30790683/10000000)⟩],
    .empty⟩

theorem checked2758 : row2758.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14058961/10000000), (17805789/10000000), (30559453/10000000)⟩],
    .empty⟩

theorem checked2759 : row2759.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3505059/2500000), (4366267/2500000), (30322959/10000000)⟩],
    .empty⟩

theorem checked2760 : row2760.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14003829/10000000), (17152131/10000000), (15047461/5000000)⟩],
    .empty⟩

theorem checked2761 : row2761.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(556941/400000), (1049567/625000), (14907613/5000000)⟩],
    .empty⟩

theorem checked2762 : row2762.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6928237/5000000), (4113533/2500000), (7384607/2500000)⟩],
    .empty⟩

theorem checked2763 : row2763.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1722551/1250000), (16116241/10000000), (14624629/5000000)⟩],
    .empty⟩

theorem checked2764 : row2764.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2734879/2000000), (788193/500000), (14466769/5000000)⟩],
    .empty⟩

theorem checked2765 : row2765.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2716183/2000000), (7720461/5000000), (14310523/5000000)⟩],
    .empty⟩

theorem checked2766 : row2766.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6729641/5000000), (1887883/1250000), (2828387/1000000)⟩],
    .empty⟩

theorem checked2767 : row2767.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1668667/1250000), (14782759/10000000), (27949803/10000000)⟩,
     ⟨(4570883/5000000), (5159753/5000000), (17116333/10000000)⟩],
    .empty⟩

theorem checked2768 : row2768.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1647957/1250000), (14425109/10000000), (13786259/5000000)⟩,
     ⟨(9088457/10000000), (2524073/2500000), (1691309/1000000)⟩],
    .empty⟩

theorem checked2769 : row2769.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(162777/125000), (564337/400000), (5429731/2000000)⟩,
     ⟨(4507131/5000000), (987489/1000000), (16655233/10000000)⟩],
    .empty⟩

theorem checked2770 : row2770.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2771 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12647581/10000000), (6889913/5000000), (13166997/5000000)⟩],
    .empty⟩

theorem checked2771 : row2771.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed197 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2758, checked2758⟩
  | ⟨1, _⟩ => ⟨row2759, checked2759⟩
  | ⟨2, _⟩ => ⟨row2760, checked2760⟩
  | ⟨3, _⟩ => ⟨row2761, checked2761⟩
  | ⟨4, _⟩ => ⟨row2762, checked2762⟩
  | ⟨5, _⟩ => ⟨row2763, checked2763⟩
  | ⟨6, _⟩ => ⟨row2764, checked2764⟩
  | ⟨7, _⟩ => ⟨row2765, checked2765⟩
  | ⟨8, _⟩ => ⟨row2766, checked2766⟩
  | ⟨9, _⟩ => ⟨row2767, checked2767⟩
  | ⟨10, _⟩ => ⟨row2768, checked2768⟩
  | ⟨11, _⟩ => ⟨row2769, checked2769⟩
  | ⟨12, _⟩ => ⟨row2770, checked2770⟩
  | ⟨13, _⟩ => ⟨row2771, checked2771⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
