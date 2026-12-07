module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6257119/10000000), (349463/200000), (8933269/5000000)⟩],
    .empty⟩

theorem checked2884 : row2884.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3199173/5000000), (3468651/2000000), (18108343/10000000)⟩],
    .empty⟩

theorem checked2885 : row2885.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(405351/625000), (16914103/10000000), (9133463/5000000)⟩],
    .empty⟩

theorem checked2886 : row2886.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1312889/2000000), (16480399/10000000), (18390441/10000000)⟩],
    .empty⟩

theorem checked2887 : row2887.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6662883/10000000), (16072313/10000000), (3701473/2000000)⟩],
    .empty⟩

theorem checked2888 : row2888.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2889 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6722007/10000000), (3907841/2500000), (18562861/10000000)⟩],
    .empty⟩

theorem checked2889 : row2889.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(846273/1250000), (3796923/2500000), (743437/400000)⟩],
    .empty⟩

theorem checked2890 : row2890.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1701719/2500000), (14741903/10000000), (2322191/1250000)⟩],
    .empty⟩

theorem checked2891 : row2891.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1707921/2500000), (893511/625000), (9269343/5000000)⟩],
    .empty⟩

theorem checked2892 : row2892.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1371639/2000000), (13888927/10000000), (18512291/10000000)⟩],
    .empty⟩

theorem checked2893 : row2893.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3476301/5000000), (6827151/5000000), (18705511/10000000)⟩],
    .empty⟩

theorem checked2894 : row2894.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6988899/10000000), (3341081/2500000), (18827083/10000000)⟩],
    .empty⟩

theorem checked2895 : row2895.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2896 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7060029/10000000), (13109283/10000000), (948019/500000)⟩],
    .empty⟩

theorem checked2896 : row2896.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2897 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6997431/10000000), (1281601/1000000), (9403091/5000000)⟩],
    .empty⟩

theorem checked2897 : row2897.check Seed.band06.val.rho (Seed.band06.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed206 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2884, checked2884⟩
  | ⟨1, _⟩ => ⟨row2885, checked2885⟩
  | ⟨2, _⟩ => ⟨row2886, checked2886⟩
  | ⟨3, _⟩ => ⟨row2887, checked2887⟩
  | ⟨4, _⟩ => ⟨row2888, checked2888⟩
  | ⟨5, _⟩ => ⟨row2889, checked2889⟩
  | ⟨6, _⟩ => ⟨row2890, checked2890⟩
  | ⟨7, _⟩ => ⟨row2891, checked2891⟩
  | ⟨8, _⟩ => ⟨row2892, checked2892⟩
  | ⟨9, _⟩ => ⟨row2893, checked2893⟩
  | ⟨10, _⟩ => ⟨row2894, checked2894⟩
  | ⟨11, _⟩ => ⟨row2895, checked2895⟩
  | ⟨12, _⟩ => ⟨row2896, checked2896⟩
  | ⟨13, _⟩ => ⟨row2897, checked2897⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
