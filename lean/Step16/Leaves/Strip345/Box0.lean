module

public import Step16.CountPlacement.Strip345

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip345

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (23/56), (1381/3360), 0, 0, (19680695879/10000000000), (-30250000000/103323653349), 2⟩, ⟨6, (1381/3360), (691/1680), 0, 0, (196828453/100000000), (-7625000000/25833734451), 2⟩, ⟨6, (691/1680), (461/1120), 0, 0, (2460623411/1250000000), (-10250000000/34448727747), 2⟩, ⟨6, (461/1120), (173/420), 0, 0, (19687121843/10000000000), (-1550000000/5167869483), 2⟩],
   [⟨6, (23/56), (173/420), (1/2), (5005753141/10000000000), (19687121843/10000000000), (-237500000/5167869483), 2⟩],
   (-6093204700181375593197586798278252273/54593911544500940414000000000000000000)⟩

theorem checked0 : input0.check 16 strip345Cell0 strip345Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (23/56), (173/420), (-1/2), (-994496543/2000000000), (19687121843/10000000000), (-237500000/5167869483), 2⟩],
   [⟨7, (23/56), (173/420), 0, (238682773/10000000000), (19687121843/10000000000), (86000000000000000000000/413429558724103357389681), 3⟩],
   (446824000000/622333796381)⟩

theorem checked1 : input1.check 16 strip345Cell1 strip345Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (23/56), (173/420), 0, (238682773/10000000000), (19687121843/10000000000), (86000000000000000000000/413429558724103357389681), 3⟩],
   [⟨7, (23/56), (173/420), (1/2), (517337617/1000000000), (19687121843/10000000000), (191000000000000000000000/413429558724103357389681), 3⟩],
   (43002846717041945629/58343793410718750000)⟩

theorem checked2 : input2.check 16 strip345Cell2 strip345Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip345Box0.domain 16)
  | 0 => some ⟨strip345Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip345Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip345Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip345Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip345
