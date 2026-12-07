module

public import Step16.CountPlacement.Strip289

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip289

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (289/840), (193/560), (1/8), (657751093/5000000000), (19010067151/10000000000), (-6812500000/33267617509), 2⟩],
   [⟨5, (289/840), (193/560), (5/32), (407825391/2500000000), (19010067151/10000000000), (-6265625000/33267617509), 2⟩],
   (-14341628671319474773208070060119393497/23979648693853439088384000000000000000)⟩

theorem checked2 : input2.check 16 strip289Cell2 strip289Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (289/840), (1157/3360), (5/32), (1681926493/10000000000), (19006171423/10000000000), (-3709375000/19956479991), 2⟩],
   [⟨5, (289/840), (1157/3360), (3/16), (999454983/5000000000), (19006171423/10000000000), (-3381250000/19956479991), 2⟩],
   (-1535752579218117187500/2814628600949003987081)⟩

theorem checked3 : input3.check 16 strip289Cell3 strip289Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (1157/3360), (193/560), (5/32), (420582507/2500000000), (19010067151/10000000000), (-6265625000/33267617509), 2⟩],
   [⟨5, (1157/3360), (193/560), (3/16), (1999320523/10000000000), (19010067151/10000000000), (-5718750000/33267617509), 2⟩],
   (-15760301458522414062500/28487534651458148053749)⟩

theorem checked4 : input4.check 16 strip289Cell4 strip289Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (193/560), (29/84), (1/8), (1316397409/10000000000), (3803566771/2000000000), (-20937500000/99843627723), 2⟩],
   [⟨5, (193/560), (29/84), (5/32), (1632182323/10000000000), (3803566771/2000000000), (-19296875000/99843627723), 2⟩],
   (-93390530472858095898439185130699965033/152174803269551476675888000000000000000)⟩

theorem checked5 : input5.check 16 strip289Cell5 strip289Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (193/560), (1159/3360), (5/32), (420695023/2500000000), (19013954627/10000000000), (-2380859375/12477907722), 2⟩],
   [⟨5, (193/560), (1159/3360), (3/16), (99988889/500000000), (19013954627/10000000000), (-1087890625/6238953861), 2⟩],
   (-31984590822914953125000/57032018657170150702189)⟩

theorem checked6 : input6.check 16 strip289Cell6 strip289Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (1159/3360), (29/84), (5/32), (10520479/62500000), (3803566771/2000000000), (-19296875000/99843627723), 2⟩],
   [⟨5, (1159/3360), (29/84), (3/16), (250035213/1250000000), (3803566771/2000000000), (-17656250000/99843627723), 2⟩],
   (-167980760653781250000/295542154914764368853)⟩

theorem checked7 : input7.check 16 strip289Cell7 strip289Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨6, (289/840), (29/84), (-13/16), (-8079672263/10000000000), (3803566771/2000000000), (-17656250000/99843627723), 2⟩],
   [⟨6, (289/840), (29/84), (-3/4), (-7418881189/10000000000), (3803566771/2000000000), (-14375000000/99843627723), 2⟩],
   (-9367274443131281250000/21382025082449869755467)⟩

theorem checked8 : input8.check 16 strip289Cell8 strip289Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨6, (289/840), (29/84), (-3/4), (-7418881189/10000000000), (3803566771/2000000000), (-14375000000/99843627723), 2⟩],
   [⟨6, (289/840), (29/84), (-1/2), (-2375734049/5000000000), (3803566771/2000000000), (-1250000000/99843627723), 2⟩],
   (-176028465123000000000/21382025082449869755467)⟩

theorem checked9 : input9.check 16 strip289Cell9 strip289Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (289/840), (29/84), (-1/2), (-2375734049/5000000000), (3803566771/2000000000), (-1250000000/99843627723), 2⟩],
   [⟨6, (289/840), (29/84), 0, (549335379/10000000000), (3803566771/2000000000), (3125000000000000000000/12480453468003120113367), 3⟩],
   (33186320018664890049/99536252113197500000)⟩

theorem checked10 : input10.check 16 strip289Cell10 strip289Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip289Box1.domain 16)
  | 2 => some ⟨strip289Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip289Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip289Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip289Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip289Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip289Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip289Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip289Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip289Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip289Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip289
