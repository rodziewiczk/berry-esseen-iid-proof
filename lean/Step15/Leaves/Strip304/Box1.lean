module

public import Step15.CountPlacement.Strip304

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip304

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (38/105), (29/80), 0, 0, (18618287381/10000000000), (-437500000000000000000/1861828737802439575391), 2⟩, ⟨5, (29/80), (61/168), 0, 0, (9312432943/5000000000), (-31250000000000000000000/130374061189651154081157), 2⟩],
   [⟨5, (38/105), (61/168), (1/8), (58434463/500000000), (9312432943/5000000000), (-7500000000000000000000/43458020396550384693719), 2⟩],
   (-5327716968352176194373710240777869217529/10612304614678185625040000000000000000000)⟩

theorem checked2 : input2.check 15 strip304Cell2 strip304Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (38/105), (29/80), (1/8), (15792119/125000000), (18618287381/10000000000), (-312500000000000000000/1861828737802439575391), 2⟩],
   [⟨5, (38/105), (29/80), (3/16), (23724497/125000000), (18618287381/10000000000), (-250000000000000000000/1861828737802439575391), 2⟩],
   (-6759340739384765625/16827790203233610692)⟩

theorem checked3 : input3.check 15 strip304Cell3 strip304Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (29/80), (61/168), (1/8), (15792167/125000000), (9312432943/5000000000), (-7500000000000000000000/43458020396550384693719), 2⟩],
   [⟨5, (29/80), (61/168), (3/16), (1897985971/10000000000), (9312432943/5000000000), (-625000000000000000000/4495657282401763933833), 2⟩],
   (-21360544155000000000/51373391349532065133)⟩

theorem checked4 : input4.check 15 strip304Cell4 strip304Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨6, (38/105), (61/168), (-13/16), (-8093045109/10000000000), (9312432943/5000000000), (-625000000000000000000/4495657282401763933833), 2⟩],
   [⟨6, (38/105), (61/168), (-3/4), (-1854826221/2500000000), (9312432943/5000000000), (-13750000000000000000000/130374061189651154081157), 2⟩],
   (-79212411199072265625/265307615366954640626)⟩

theorem checked5 : input5.check 15 strip304Cell5 strip304Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(61/64),
   [0],
   [⟨5, (38/105), (61/168), (1/4), (487892609/2000000000), (9312432943/5000000000), (-13750000000000000000000/130374061189651154081157), 2⟩],
   [⟨5, (38/105), (61/168), (1/2), (5002354547/10000000000), (9312432943/5000000000), (19531250000000000000/679031568837477603867), 2⟩],
   (43635156250/339856671009)⟩

theorem checked6 : input6.check 15 strip304Cell6 strip304Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨6, (38/105), (61/168), (-1/2), (-4708035453/10000000000), (9312432943/5000000000), (19531250000000000000/679031568837477603867), 2⟩],
   [⟨6, (38/105), (61/168), 0, (633439657/10000000000), (9312432943/5000000000), (605468750000000000000/2037094706512432811601), 3⟩],
   (77557470589531214443/217508269445760000000)⟩

theorem checked7 : input7.check 15 strip304Cell7 strip304Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip304Box1.domain 15)
  | 2 => some ⟨strip304Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip304Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip304Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip304Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip304Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip304Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip304Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip304
