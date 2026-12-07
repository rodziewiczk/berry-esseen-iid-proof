module

public import Step16.CountPlacement.Strip221

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip221

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (221/840), (37/140), (-1/4), (-213488651/1000000000), (8819042477/5000000000), (-4187500000/15433324333), 2⟩],
   [⟨4, (221/840), (37/140), 0, (344627053/10000000000), (8819042477/5000000000), (-2000000000/15433324333), 2⟩],
   (-1370123646588244025525311992271858602827/3171127155380204739675937500000000000000)⟩

theorem checked4 : input4.check 16 strip221Cell4 strip221Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (221/840), (37/140), 0, (344627053/10000000000), (8819042477/5000000000), (-2000000000/15433324333), 2⟩],
   [⟨4, (221/840), (37/140), (1/8), (1603244759/10000000000), (8819042477/5000000000), (-906250000/15433324333), 2⟩],
   (-1793010803164000000000/10147606897216655166963)⟩

theorem checked5 : input5.check 16 strip221Cell5 strip221Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (221/840), (37/140), (1/8), (1603244759/10000000000), (8819042477/5000000000), (-906250000/15433324333), 2⟩],
   [⟨4, (221/840), (37/140), (3/16), (279364517/1250000000), (8819042477/5000000000), (-359375000/15433324333), 2⟩],
   (-470345996744312500000/10147606897216655166963)⟩

theorem checked6 : input6.check 16 strip221Cell6 strip221Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (221/840), (443/1680), (-13/16), (-726743731/1000000000), (4406334179/2500000000), (-828125000/46266508869), 2⟩],
   [⟨5, (221/840), (443/1680), (-3/4), (-816136963/1250000000), (4406334179/2500000000), (500000000000000000000/28471697772007117924443), 2⟩],
   (223412000000/2362136103197)⟩

theorem checked7 : input7.check 16 strip221Cell7 strip221Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (443/1680), (37/140), (-13/16), (-455323517/625000000), (8819042477/5000000000), (-359375000/15433324333), 2⟩],
   [⟨5, (443/1680), (37/140), (-3/4), (-1637289011/2500000000), (8819042477/5000000000), (500000000000000000000/41155531564010288882891), 2⟩],
   (1102920000000/15282477674281)⟩

theorem checked8 : input8.check 16 strip221Cell8 strip221Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (221/840), (37/140), (-3/4), (-6653958531/10000000000), (8819042477/5000000000), (500000000000000000000/41155531564010288882891), 2⟩],
   [⟨5, (221/840), (37/140), (-1/2), (-3715168347/10000000000), (8819042477/5000000000), (19000000000000000000000/123466594692030866648673), 2⟩],
   (180323732970336766671/501953921929362500000)⟩

theorem checked9 : input9.check 16 strip221Cell9 strip221Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip221Box1.domain 16)
  | 4 => some ⟨strip221Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip221Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip221Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip221Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip221Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip221Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip221Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip221
