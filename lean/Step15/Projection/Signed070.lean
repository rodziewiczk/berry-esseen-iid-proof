module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row980 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1407847/2000000), (14785657/10000000), (2553183/1250000)⟩],
    .empty⟩

theorem checked980 : row980.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row981 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7050127/10000000), (7345521/5000000), (10203631/5000000)⟩],
    .empty⟩

theorem checked981 : row981.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row982 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7059313/10000000), (907467/625000), (20383983/10000000)⟩],
    .empty⟩

theorem checked982 : row982.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row983 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7066773/10000000), (717403/500000), (20355703/10000000)⟩],
    .empty⟩

theorem checked983 : row983.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row984 : ProjectionRecord :=
  ⟨.defect,
    [⟨(175911/250000), (3533949/2500000), (20286403/10000000)⟩],
    .empty⟩

theorem checked984 : row984.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row985 : ProjectionRecord :=
  ⟨.defect,
    [⟨(880051/1250000), (1396483/1000000), (20248469/10000000)⟩],
    .empty⟩

theorem checked985 : row985.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row986 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3521307/5000000), (13794123/10000000), (2525719/1250000)⟩],
    .empty⟩

theorem checked986 : row986.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row987 : ProjectionRecord :=
  ⟨.defect,
    [⟨(140861/200000), (6811853/5000000), (806333/400000)⟩],
    .empty⟩

theorem checked987 : row987.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row988 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3508231/5000000), (6712431/5000000), (10040627/5000000)⟩,
     ⟨(154241/312500), (2135011/2500000), (12128949/10000000)⟩],
    .empty⟩

theorem checked988 : row988.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row989 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7013349/10000000), (6627573/5000000), (156443/78125)⟩,
     ⟨(4927623/10000000), (8437391/10000000), (12096593/10000000)⟩],
    .empty⟩

theorem checked989 : row989.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row990 : ProjectionRecord :=
  ⟨.defect,
    [⟨(350423/500000), (2617841/2000000), (19963663/10000000)⟩,
     ⟨(4918679/10000000), (8334557/10000000), (1507663/1250000)⟩],
    .empty⟩

theorem checked990 : row990.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row991 : ProjectionRecord :=
  ⟨.defect,
    [⟨(696739/1000000), (12889609/10000000), (794573/400000)⟩,
     ⟨(2453027/5000000), (8227153/10000000), (750867/625000)⟩],
    .empty⟩

theorem checked991 : row991.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row992 : ProjectionRecord :=
  ⟨.defect,
    [⟨(86987/125000), (6363983/5000000), (9897303/5000000)⟩,
     ⟨(2447671/5000000), (8124127/10000000), (11972679/10000000)⟩],
    .empty⟩

theorem checked992 : row992.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row993 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6888047/10000000), (12566697/10000000), (977137/500000)⟩,
     ⟨(4850583/10000000), (2002867/2500000), (2949643/2500000)⟩],
    .empty⟩

theorem checked993 : row993.check Seed.band02.val.rho (Seed.band02.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed070 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row980, checked980⟩
  | ⟨1, _⟩ => ⟨row981, checked981⟩
  | ⟨2, _⟩ => ⟨row982, checked982⟩
  | ⟨3, _⟩ => ⟨row983, checked983⟩
  | ⟨4, _⟩ => ⟨row984, checked984⟩
  | ⟨5, _⟩ => ⟨row985, checked985⟩
  | ⟨6, _⟩ => ⟨row986, checked986⟩
  | ⟨7, _⟩ => ⟨row987, checked987⟩
  | ⟨8, _⟩ => ⟨row988, checked988⟩
  | ⟨9, _⟩ => ⟨row989, checked989⟩
  | ⟨10, _⟩ => ⟨row990, checked990⟩
  | ⟨11, _⟩ => ⟨row991, checked991⟩
  | ⟨12, _⟩ => ⟨row992, checked992⟩
  | ⟨13, _⟩ => ⟨row993, checked993⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
