module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2758 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12105449/10000000), (17807123/10000000), (30527483/10000000)⟩],
    .empty⟩

theorem checked2758 : row2758.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row2759 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12079723/10000000), (8752987/5000000), (30307271/10000000)⟩],
    .empty⟩

theorem checked2759 : row2759.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row2760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12046903/10000000), (1716833/1000000), (15036833/5000000)⟩],
    .empty⟩

theorem checked2760 : row2760.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row2761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12031841/10000000), (4214257/2500000), (29847117/10000000)⟩],
    .empty⟩

theorem checked2761 : row2761.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row2762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11972329/10000000), (8255247/5000000), (14788943/5000000)⟩],
    .empty⟩

theorem checked2762 : row2762.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row2763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11916517/10000000), (8088239/5000000), (5861037/2000000)⟩],
    .empty⟩

theorem checked2763 : row2763.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row2764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11852753/10000000), (15843473/10000000), (7254997/2500000)⟩],
    .empty⟩

theorem checked2764 : row2764.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row2765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1176389/1000000), (15506951/10000000), (28709/10000)⟩],
    .empty⟩

theorem checked2765 : row2765.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row2766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5842387/5000000), (1518863/1000000), (28400251/10000000)⟩],
    .empty⟩

theorem checked2766 : row2766.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row2767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5791119/5000000), (14856423/10000000), (2806767/1000000)⟩],
    .empty⟩

theorem checked2767 : row2767.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row2768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5744309/5000000), (14540687/10000000), (27737141/10000000)⟩],
    .empty⟩

theorem checked2768 : row2768.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row2769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5675441/5000000), (3547921/2500000), (13683457/5000000)⟩],
    .empty⟩

theorem checked2769 : row2769.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row2770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11211889/10000000), (13879493/10000000), (6736529/2500000)⟩],
    .empty⟩

theorem checked2770 : row2770.check Seed.band06.val.rho (Seed.band06.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row2771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5443549/5000000), (13556603/10000000), (6533547/2500000)⟩],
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

end Sharp.Seventeen.Projection
