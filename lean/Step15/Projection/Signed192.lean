module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17946049/10000000), (161633/100000), (9275077/2500000)⟩],
    .empty⟩

theorem checked2688 : row2688.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row2689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17919391/10000000), (8069739/5000000), (18487409/5000000)⟩],
    .empty⟩

theorem checked2689 : row2689.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8945897/5000000), (16114179/10000000), (36848333/10000000)⟩],
    .empty⟩

theorem checked2690 : row2690.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row2691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4458379/2500000), (16026669/10000000), (36701313/10000000)⟩],
    .empty⟩

theorem checked2691 : row2691.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row2692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17804067/10000000), (15945443/10000000), (18286451/5000000)⟩],
    .empty⟩

theorem checked2692 : row2692.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row2693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17773707/10000000), (3172857/2000000), (18221769/5000000)⟩],
    .empty⟩

theorem checked2693 : row2693.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row2694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8847271/5000000), (15745481/10000000), (36281799/10000000)⟩],
    .empty⟩

theorem checked2694 : row2694.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row2695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17662387/10000000), (7832273/5000000), (36150597/10000000)⟩],
    .empty⟩

theorem checked2695 : row2695.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row2696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8800083/5000000), (15560767/10000000), (17999671/5000000)⟩],
    .empty⟩

theorem checked2696 : row2696.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row2697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1097891/625000), (387001/250000), (17933171/5000000)⟩],
    .empty⟩

theorem checked2697 : row2697.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row2698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17510151/10000000), (15399401/10000000), (35694183/10000000)⟩],
    .empty⟩

theorem checked2698 : row2698.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row2699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8676097/5000000), (7641449/5000000), (35391833/10000000)⟩],
    .empty⟩

theorem checked2699 : row2699.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row2700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8619639/5000000), (15202517/10000000), (4389743/1250000)⟩],
    .empty⟩

theorem checked2700 : row2700.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row2701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17096753/10000000), (7549953/5000000), (17411659/5000000)⟩],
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

end Sharp.Step15.Projection
