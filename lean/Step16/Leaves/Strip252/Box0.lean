module

public import Step16.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip252

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (3/10), (253/840), 0, (346071869/10000000000), (3670202377/2000000000), (-43000000000/96342812391), 3⟩],
   [⟨4, (3/10), (253/840), (1/8), (313828001/2000000000), (3670202377/2000000000), (-36437500000/96342812391), 3⟩],
   (-1080532532529000387509324186956748859/923976566675719210000000000000000000)⟩

theorem checked0 : input0.check 16 strip252Cell0 strip252Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (3/10), (101/336), (1/8), (208577953/1250000000), (1834067571/1000000000), (-35937500000/96288547467), 3⟩],
   [⟨4, (3/10), (101/336), (5/32), (396062911/2000000000), (1834067571/1000000000), (-34296875000/96288547467), 3⟩],
   (-5900126779158203125/5165992458509762432)⟩

theorem checked1 : input1.check 16 strip252Cell1 strip252Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (3/10), (1009/3360), (5/32), (2030538241/10000000000), (4583873461/2500000000), (-1702343750/4813067133), 3⟩],
   [⟨4, (3/10), (1009/3360), (3/16), (468897357/2000000000), (4583873461/2500000000), (-1620312500/4813067133), 2⟩],
   (-1292987647872265625/1179850670436640428)⟩

theorem checked2 : input2.check 16 strip252Cell2 strip252Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (1009/3360), (101/336), (5/32), (1016813717/5000000000), (1834067571/1000000000), (-34296875000/96288547467), 3⟩],
   [⟨4, (1009/3360), (101/336), (3/16), (2347572413/10000000000), (1834067571/1000000000), (-32656250000/96288547467), 2⟩],
   (-60314354736007025390625/54707837073152051522012)⟩

theorem checked3 : input3.check 16 strip252Cell3 strip252Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (101/336), (253/840), (1/8), (837461123/5000000000), (3670202377/2000000000), (-36437500000/96342812391), 3⟩],
   [⟨4, (101/336), (253/840), (5/32), (993288851/5000000000), (3670202377/2000000000), (-34796875000/96342812391), 3⟩],
   (-506518613059764375000/438611676200963908987)⟩

theorem checked4 : input4.check 16 strip252Cell4 strip252Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (101/336), (337/1120), (5/32), (1018384967/5000000000), (4586462097/2500000000), (-1439453125/4013154334), 3⟩],
   [⟨4, (101/336), (337/1120), (3/16), (18805693/80000000), (4586462097/2500000000), (-685546875/2006577167), 3⟩],
   (-78553303198553750000/70830078188815373251)⟩

theorem checked5 : input5.check 16 strip252Cell5 strip252Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (337/1120), (253/840), (5/32), (2039965733/10000000000), (3670202377/2000000000), (-34796875000/96342812391), 3⟩],
   [⟨4, (337/1120), (253/840), (3/16), (1176952201/5000000000), (3670202377/2000000000), (-33156250000/96342812391), 3⟩],
   (-1007356853409867187500/903002298612180383933)⟩

theorem checked6 : input6.check 16 strip252Cell6 strip252Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (3/10), (101/336), (-13/16), (-7769816691/10000000000), (1834067571/1000000000), (-32656250000/96288547467), 2⟩],
   [⟨5, (3/10), (101/336), (-3/4), (-286193619/400000000), (1834067571/1000000000), (-29375000000/96288547467), 2⟩],
   (-2553365771322265625/2582996229254881216)⟩

theorem checked7 : input7.check 16 strip252Cell7 strip252Box0.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (101/336), (253/840), (-13/16), (-7770063427/10000000000), (3670202377/2000000000), (-33156250000/96342812391), 3⟩],
   [⟨5, (101/336), (253/840), (-3/4), (-447298201/625000000), (3670202377/2000000000), (-29875000000/96342812391), 2⟩],
   (-9352845579341250000/9332163323424764021)⟩

theorem checked8 : input8.check 16 strip252Cell8 strip252Box0.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (3/10), (253/840), (-3/4), (-290173357/400000000), (3670202377/2000000000), (-29875000000/96342812391), 2⟩],
   [⟨5, (3/10), (253/840), (-1/2), (-4741335001/10000000000), (3670202377/2000000000), (-16750000000/96342812391), 2⟩],
   (-1328570163884192126851451/2069707509353611030400000)⟩

theorem checked9 : input9.check 16 strip252Cell9 strip252Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip252Box0.domain 16)
  | 0 => some ⟨strip252Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip252Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip252Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip252Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip252Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip252Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip252Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip252Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip252Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip252Cell9, input9.certify checked9⟩
  | _ => none

theorem covers0 : strip252Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip252
