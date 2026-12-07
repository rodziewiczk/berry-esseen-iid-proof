module

public import Seventeen.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip255

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (17/56), (32/105), (-1/2), (-1202380001/2500000000), (3795784749/2000000000), (-3250000000000000000000/9058122694487359827621), 3⟩],
   [⟨5, (17/56), (32/105), 0, (56890251/5000000000), (3795784749/2000000000), (-500000000000000000000/5244176296808471479149), 2⟩],
   (-160534380505242908308846676077270629/534366607131238610000000000000000000)⟩

theorem checked2 : input2.check 17 strip255Cell2 strip255Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (17/56), (32/105), 0, (56890251/5000000000), (3795784749/2000000000), (-500000000000000000000/5244176296808471479149), 2⟩],
   [⟨5, (17/56), (32/105), (1/16), (744409913/10000000000), (3795784749/2000000000), (-6218750000000000000000/99639349639360958103831), 2⟩],
   (-129243641657900000/694676589270610193)⟩

theorem checked3 : input3.check 17 strip255Cell3 strip255Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (17/56), (73/240), (1/16), (26693297/312500000), (3793699089/2000000000), (-1625000000000000000000/28452743162845135348599), 2⟩],
   [⟨5, (17/56), (73/240), (1/8), (297321/2000000), (3793699089/2000000000), (-62500000000000000000/2586613014804103213509), 2⟩],
   (-207189754960000000/3048728744546371439)⟩

theorem checked4 : input4.check 17 strip255Cell4 strip255Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (73/240), (32/105), (1/16), (847389371/10000000000), (3795784749/2000000000), (-6218750000000000000000/99639349639360958103831), 2⟩],
   [⟨5, (73/240), (32/105), (1/8), (739805497/5000000000), (3795784749/2000000000), (-62500000000000000000/2119986162539594853273), 2⟩],
   (-3335786502963750000/38320372397276058203)⟩

theorem checked5 : input5.check 17 strip255Cell5 strip255Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (17/56), (73/240), (1/8), (297321/2000000), (3793699089/2000000000), (-62500000000000000000/2586613014804103213509), 2⟩],
   [⟨5, (17/56), (73/240), (3/16), (2119528151/10000000000), (3793699089/2000000000), (250000000000000000000/28452743169036694590873), 2⟩],
   (55853000000/1016157462307)⟩

theorem checked6 : input6.check 17 strip255Cell6 strip255Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (73/240), (32/105), (1/8), (739805497/5000000000), (3795784749/2000000000), (-62500000000000000000/2119986162539594853273), 2⟩],
   [⟨5, (73/240), (32/105), (3/16), (33006979/156250000), (3795784749/2000000000), (687500000000000000000/199278699322062857460537), 2⟩],
   (319160000000/9347522188753)⟩

theorem checked7 : input7.check 17 strip255Cell7 strip255Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(45/64),
   [(5/4)],
   [⟨6, (17/56), (32/105), (-13/16), (-7695699659/10000000000), (3795784749/2000000000), (687500000000000000000/199278699322062857460537), 2⟩],
   [⟨6, (17/56), (32/105), (-3/4), (-6970220879/10000000000), (3795784749/2000000000), (7250000000000000000000/199278699322062857460537), 2⟩],
   (558530000000/3048472386921)⟩

theorem checked8 : input8.check 17 strip255Cell8 strip255Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨6, (17/56), (32/105), (-3/4), (-6970220879/10000000000), (3795784749/2000000000), (7250000000000000000000/199278699322062857460537), 2⟩],
   [⟨6, (17/56), (32/105), (-1/2), (-1021198917/2500000000), (3795784749/2000000000), (33500000000000000000000/199278699322062857460537), 3⟩],
   (32665493604951193/95264762091281250)⟩

theorem checked9 : input9.check 17 strip255Cell9 strip255Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip255Box1.domain 17)
  | 2 => some ⟨strip255Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip255Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip255Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip255Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip255Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip255Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip255Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip255Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip255Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip255
