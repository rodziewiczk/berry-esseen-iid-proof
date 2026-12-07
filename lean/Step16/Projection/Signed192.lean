module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16650479/10000000), (1603373/1000000), (9247113/2500000)⟩],
    .empty⟩

theorem checked2688 : row2688.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row2689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4156329/2500000), (16010147/10000000), (3686309/1000000)⟩],
    .empty⟩

theorem checked2689 : row2689.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16599277/10000000), (249767/156250), (9184183/2500000)⟩],
    .empty⟩

theorem checked2690 : row2690.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row2691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8273279/5000000), (15899471/10000000), (36591211/10000000)⟩],
    .empty⟩

theorem checked2691 : row2691.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row2692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4129697/2500000), (316371/200000), (36462919/10000000)⟩],
    .empty⟩

theorem checked2692 : row2692.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row2693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2061271/1250000), (15737697/10000000), (36333673/10000000)⟩],
    .empty⟩

theorem checked2693 : row2693.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row2694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3283737/2000000), (15621389/10000000), (2260871/625000)⟩],
    .empty⟩

theorem checked2694 : row2694.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row2695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4097097/2500000), (15540757/10000000), (7208569/2000000)⟩],
    .empty⟩

theorem checked2695 : row2695.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row2696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8165971/5000000), (3087769/2000000), (35893041/10000000)⟩],
    .empty⟩

theorem checked2696 : row2696.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row2697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16300007/10000000), (15358421/10000000), (17880073/5000000)⟩],
    .empty⟩

theorem checked2697 : row2697.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row2698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1624729/1000000), (3819521/2500000), (35588031/10000000)⟩],
    .empty⟩

theorem checked2698 : row2698.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row2699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8051017/5000000), (3791017/2500000), (7057491/2000000)⟩],
    .empty⟩

theorem checked2699 : row2699.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row2700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3999033/2500000), (3770997/2500000), (700269/200000)⟩],
    .empty⟩

theorem checked2700 : row2700.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row2701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3966117/2500000), (18729/12500), (34720023/10000000)⟩],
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

end Sharp.Step16.Projection
