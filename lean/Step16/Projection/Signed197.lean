module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1302431/1000000), (3589907/2000000), (15323623/5000000)⟩],
    .empty⟩

theorem checked2758 : row2758.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1624239/1250000), (8822341/5000000), (30423801/10000000)⟩],
    .empty⟩

theorem checked2759 : row2759.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2591661/2000000), (8652769/5000000), (30188799/10000000)⟩],
    .empty⟩

theorem checked2760 : row2760.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12942591/10000000), (8496739/5000000), (14980781/5000000)⟩],
    .empty⟩

theorem checked2761 : row2761.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12871161/10000000), (16638681/10000000), (29685491/10000000)⟩],
    .empty⟩

theorem checked2762 : row2762.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20016/15625), (10189/6250), (29410911/10000000)⟩],
    .empty⟩

theorem checked2763 : row2763.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12740869/10000000), (15967147/10000000), (7280973/2500000)⟩],
    .empty⟩

theorem checked2764 : row2764.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2528833/2000000), (3905839/2500000), (28810717/10000000)⟩],
    .empty⟩

theorem checked2765 : row2765.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(502339/400000), (15302911/10000000), (28500251/10000000)⟩],
    .empty⟩

theorem checked2766 : row2766.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3111797/2500000), (7484041/5000000), (14082771/5000000)⟩],
    .empty⟩

theorem checked2767 : row2767.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3086519/2500000), (7325123/5000000), (2783339/1000000)⟩],
    .empty⟩

theorem checked2768 : row2768.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12195611/10000000), (357431/250000), (13729951/5000000)⟩],
    .empty⟩

theorem checked2769 : row2769.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6023117/5000000), (2796597/2000000), (211232/78125)⟩],
    .empty⟩

theorem checked2770 : row2770.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5849169/5000000), (6828723/5000000), (163903/62500)⟩],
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

end Sharp.Step16.Projection
