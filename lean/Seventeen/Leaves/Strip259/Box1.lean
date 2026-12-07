module

public import Seventeen.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip259

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (37/120), (13/42), (-1/2), (-961411611/2000000000), (23826259/12500000), (-80000000000000000000000/200140575553469809360179), 3⟩],
   [⟨5, (37/120), (13/42), 0, (69400493/10000000000), (23826259/12500000), (-2500000000000000000000/18194597777588164487289), 2⟩],
   (-2180411371382290216858388761948984131/4883257284789848672000000000000000000)⟩

theorem checked2 : input2.check 17 strip259Cell2 strip259Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (37/120), (13/42), 0, (69400493/10000000000), (23826259/12500000), (-2500000000000000000000/18194597777588164487289), 2⟩],
   [⟨5, (37/120), (13/42), (1/16), (174375743/2500000000), (23826259/12500000), (-20937500000000000000000/200140575553469809360179), 2⟩],
   (-2369276297859375/7097757681380594)⟩

theorem checked3 : input3.check 17 strip259Cell3 strip259Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (37/120), (173/560), (1/16), (403146623/5000000000), (595339899/312500000), (-828125000000000000000/8334758585246392494811), 2⟩],
   [⟨5, (37/120), (173/560), (1/8), (1437173063/10000000000), (595339899/312500000), (-554687500000000000000/8334758585246392494811), 2⟩],
   (-2708007379600000000/12383070797610639893)⟩

theorem checked4 : input4.check 17 strip259Cell4 strip259Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (173/560), (13/42), (1/16), (801333683/10000000000), (23826259/12500000), (-20937500000000000000000/200140575553469809360179), 2⟩],
   [⟨5, (173/560), (13/42), (1/8), (1432028141/10000000000), (23826259/12500000), (-14375000000000000000000/200140575553469809360179), 2⟩],
   (-14817241126296875/62476582858645308)⟩

theorem checked5 : input5.check 17 strip259Cell5 strip259Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (37/120), (173/560), (1/8), (1437173063/10000000000), (595339899/312500000), (-554687500000000000000/8334758585246392494811), 2⟩],
   [⟨5, (37/120), (173/560), (3/16), (2069431681/10000000000), (595339899/312500000), (-281250000000000000000/8334758585246392494811), 2⟩],
   (-678855419875000000/6667807352559575327)⟩

theorem checked6 : input6.check 17 strip259Cell6 strip259Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (173/560), (13/42), (1/8), (1432028141/10000000000), (23826259/12500000), (-14375000000000000000000/200140575553469809360179), 2⟩],
   [⟨5, (173/560), (13/42), (3/16), (412841911/2000000000), (23826259/12500000), (-7812500000000000000000/200140575553469809360179), 2⟩],
   (-44581152916781250/369653115246984739)⟩

theorem checked7 : input7.check 17 strip259Cell7 strip259Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(23/32),
   [(5/4)],
   [⟨6, (37/120), (13/42), (-13/16), (-7802171271/10000000000), (23826259/12500000), (-7812500000000000000000/200140575553469809360179), 2⟩],
   [⟨6, (37/120), (13/42), (-3/4), (-3546341673/5000000000), (23826259/12500000), (-1250000000000000000000/200140575553469809360179), 2⟩],
   (119685000000/7091016287857)⟩

theorem checked8 : input8.check 17 strip259Cell8 strip259Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨6, (37/120), (13/42), (-3/4), (-3546341673/5000000000), (23826259/12500000), (-1250000000000000000000/200140575553469809360179), 2⟩],
   [⟨6, (37/120), (13/42), (-1/2), (-2130446183/5000000000), (23826259/12500000), (5000000000000000000000/40028115119362191929751), 2⟩],
   (3011587304422491/8863770359821250)⟩

theorem checked9 : input9.check 17 strip259Cell9 strip259Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip259Box1.domain 17)
  | 2 => some ⟨strip259Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip259Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip259Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip259Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip259Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip259Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip259Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip259Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip259Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip259
