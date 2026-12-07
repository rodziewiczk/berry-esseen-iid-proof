module

public import Step15.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip255

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/56), (32/105), (-1/2), (-2242861321/5000000000), (17827594601/10000000000), (-6250000000000000000000/10399430182016240256689), 3⟩],
   [⟨4, (17/56), (32/105), 0, (40056341/2500000000), (17827594601/10000000000), (-10000000000000000000000/31198290546048720770067), 3⟩],
   (-457042910313536141264302226573301/484493400670820937500000000000000)⟩

theorem checked0 : input0.check 15 strip255Cell0 strip255Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/56), (32/105), 0, (40056341/2500000000), (17827594601/10000000000), (-10000000000000000000000/31198290546048720770067), 3⟩],
   [⟨4, (17/56), (32/105), (1/16), (776710023/10000000000), (17827594601/10000000000), (-2968750000000000000000/10399430182016240256689), 2⟩],
   (-1361889375000000/1550378882146627)⟩

theorem checked1 : input1.check 15 strip255Cell1 strip255Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/56), (73/240), (1/16), (435436623/5000000000), (445444973/250000000), (-2500000000000000000000/8908899458290732819443), 2⟩],
   [⟨4, (17/56), (73/240), (1/8), (74735269/500000000), (445444973/250000000), (-312500000000000000000/1272699922612961831349), 2⟩],
   (-9146577168000000000/11762719594283832629)⟩

theorem checked2 : input2.check 15 strip255Cell2 strip255Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (73/240), (32/105), (1/16), (872061981/10000000000), (17827594601/10000000000), (-2968750000000000000000/10399430182016240256689), 2⟩],
   [⟨4, (73/240), (32/105), (1/8), (1495725367/10000000000), (17827594601/10000000000), (-7812500000000000000000/31198290546048720770067), 2⟩],
   (-67684620937500000/85523388924206017)⟩

theorem checked3 : input3.check 15 strip255Cell3 strip255Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/56), (73/240), (1/8), (74735269/500000000), (445444973/250000000), (-312500000000000000000/1272699922612961831349), 2⟩],
   [⟨4, (17/56), (73/240), (3/16), (2123933173/10000000000), (445444973/250000000), (-625000000000000000000/2969633152763577606481), 2⟩],
   (-7887839186625000000/11762719594283832629)⟩

theorem checked4 : input4.check 15 strip255Cell4 strip255Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (73/240), (32/105), (1/8), (1495725367/10000000000), (17827594601/10000000000), (-7812500000000000000000/31198290546048720770067), 2⟩],
   [⟨4, (73/240), (32/105), (3/16), (2124887451/10000000000), (17827594601/10000000000), (-6718750000000000000000/31198290546048720770067), 2⟩],
   (-58584161250000000/85523388924206017)⟩

theorem checked5 : input5.check 15 strip255Cell5 strip255Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (17/56), (32/105), (-13/16), (-7885689287/10000000000), (17827594601/10000000000), (-6718750000000000000000/31198290546048720770067), 2⟩],
   [⟨5, (17/56), (32/105), (-3/4), (-7225676791/10000000000), (17827594601/10000000000), (-1875000000000000000000/10399430182016240256689), 2⟩],
   (-1034065647496044257493/1550378882146627000000)⟩

theorem checked6 : input6.check 15 strip255Cell6 strip255Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip255Box0.domain 15)
  | 0 => some ⟨strip255Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip255Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip255Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip255Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip255Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip255Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip255Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip255Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip255
