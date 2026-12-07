module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5655993/5000000), (8843571/5000000), (30426697/10000000)⟩],
    .empty⟩

theorem checked2758 : row2758.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11289269/10000000), (17388409/10000000), (15104311/5000000)⟩],
    .empty⟩

theorem checked2759 : row2759.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1407443/1250000), (17052821/10000000), (5995367/2000000)⟩],
    .empty⟩

theorem checked2760 : row2760.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2811273/2500000), (8371081/5000000), (7437717/2500000)⟩],
    .empty⟩

theorem checked2761 : row2761.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17493/15625), (656129/400000), (29487887/10000000)⟩],
    .empty⟩

theorem checked2762 : row2762.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11144021/10000000), (16071151/10000000), (14608393/5000000)⟩],
    .empty⟩

theorem checked2763 : row2763.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11084483/10000000), (3935663/2500000), (7233173/2500000)⟩],
    .empty⟩

theorem checked2764 : row2764.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2750709/2500000), (15409747/10000000), (572481/200000)⟩],
    .empty⟩

theorem checked2765 : row2765.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10929333/10000000), (15093243/10000000), (5663353/2000000)⟩],
    .empty⟩

theorem checked2766 : row2766.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10834289/10000000), (7381661/5000000), (13993017/5000000)⟩],
    .empty⟩

theorem checked2767 : row2767.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5373549/5000000), (14449383/10000000), (27656891/10000000)⟩],
    .empty⟩

theorem checked2768 : row2768.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10620147/10000000), (14103851/10000000), (6822371/2500000)⟩],
    .empty⟩

theorem checked2769 : row2769.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2098029/2000000), (862089/625000), (26869889/10000000)⟩],
    .empty⟩

theorem checked2770 : row2770.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10185559/10000000), (6736423/5000000), (26059117/10000000)⟩],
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

end Sharp.Eighteen.Projection
