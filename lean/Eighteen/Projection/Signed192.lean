module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7278483/5000000), (1582267/1000000), (36801499/10000000)⟩],
    .empty⟩

theorem checked2688 : row2688.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row2689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7267471/5000000), (1580059/1000000), (36677649/10000000)⟩],
    .empty⟩

theorem checked2689 : row2689.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7256067/5000000), (3944251/2500000), (1462111/400000)⟩],
    .empty⟩

theorem checked2690 : row2690.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row2691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7234233/5000000), (15695581/10000000), (1820543/500000)⟩],
    .empty⟩

theorem checked2691 : row2691.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row2692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14444113/10000000), (3123233/2000000), (36283997/10000000)⟩],
    .empty⟩

theorem checked2692 : row2692.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row2693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2877149/2000000), (620191/400000), (1129051/312500)⟩],
    .empty⟩

theorem checked2693 : row2693.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row2694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7179939/5000000), (15425521/10000000), (7200169/2000000)⟩],
    .empty⟩

theorem checked2694 : row2694.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row2695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3583317/2500000), (15346323/10000000), (17935551/5000000)⟩],
    .empty⟩

theorem checked2695 : row2695.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row2696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(71431/50000), (15248283/10000000), (35724717/10000000)⟩],
    .empty⟩

theorem checked2696 : row2696.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row2697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22813/16000), (7584623/5000000), (35593119/10000000)⟩],
    .empty⟩

theorem checked2697 : row2697.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row2698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14208703/10000000), (15090277/10000000), (553373/156250)⟩],
    .empty⟩

theorem checked2698 : row2698.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row2699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14084869/10000000), (14981169/10000000), (17560451/5000000)⟩],
    .empty⟩

theorem checked2699 : row2699.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row2700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6995953/5000000), (1490241/1000000), (6969877/2000000)⟩],
    .empty⟩

theorem checked2700 : row2700.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row2701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6939371/5000000), (14805313/10000000), (6912089/2000000)⟩],
    .empty⟩

theorem checked2701 : row2701.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed192 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2688, checked2688⟩
  | ⟨1, _⟩ => ⟨row2689, checked2689⟩
  | ⟨2, _⟩ => ⟨row2690, checked2690⟩
  | ⟨3, _⟩ => ⟨row2691, checked2691⟩
  | ⟨4, _⟩ => ⟨row2692, checked2692⟩
  | ⟨5, _⟩ => ⟨row2693, checked2693⟩
  | ⟨6, _⟩ => ⟨row2694, checked2694⟩
  | ⟨7, _⟩ => ⟨row2695, checked2695⟩
  | ⟨8, _⟩ => ⟨row2696, checked2696⟩
  | ⟨9, _⟩ => ⟨row2697, checked2697⟩
  | ⟨10, _⟩ => ⟨row2698, checked2698⟩
  | ⟨11, _⟩ => ⟨row2699, checked2699⟩
  | ⟨12, _⟩ => ⟨row2700, checked2700⟩
  | ⟨13, _⟩ => ⟨row2701, checked2701⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
