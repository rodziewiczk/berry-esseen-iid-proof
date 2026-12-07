module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15535711/10000000), (796337/500000), (18448017/5000000)⟩],
    .empty⟩

theorem checked2688 : row2688.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row2689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15511889/10000000), (3975839/2500000), (36770779/10000000)⟩],
    .empty⟩

theorem checked2689 : row2689.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15487243/10000000), (15878497/10000000), (18322263/5000000)⟩],
    .empty⟩

theorem checked2690 : row2690.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row2691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15439131/10000000), (3158897/2000000), (36500271/10000000)⟩],
    .empty⟩

theorem checked2691 : row2691.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row2692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15412863/10000000), (785691/500000), (36372079/10000000)⟩],
    .empty⟩

theorem checked2692 : row2692.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row2693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3077159/2000000), (15633223/10000000), (3624293/1000000)⟩],
    .empty⟩

theorem checked2693 : row2693.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row2694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15320717/10000000), (3879769/2500000), (18042461/5000000)⟩],
    .empty⟩

theorem checked2694 : row2694.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row2695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7646039/5000000), (7719349/5000000), (8988481/2500000)⟩],
    .empty⟩

theorem checked2695 : row2695.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row2696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15240433/10000000), (15338369/10000000), (7161069/2000000)⟩],
    .empty⟩

theorem checked2696 : row2696.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row2697 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15210257/10000000), (15258197/10000000), (17836269/5000000)⟩],
    .empty⟩

theorem checked2697 : row2697.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row2698 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3032109/2000000), (7589057/5000000), (1775023/500000)⟩],
    .empty⟩

theorem checked2698 : row2698.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row2699 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1502611/1000000), (15066251/10000000), (17600713/5000000)⟩],
    .empty⟩

theorem checked2699 : row2699.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row2700 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14926401/10000000), (14986423/10000000), (1397093/400000)⟩],
    .empty⟩

theorem checked2700 : row2700.check Seed.band06.val.rho (Seed.band06.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row2701 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14804017/10000000), (7443589/5000000), (8658729/2500000)⟩],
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

end Sharp.Seventeen.Projection
