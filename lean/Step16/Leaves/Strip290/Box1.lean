module

public import Step16.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip290

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (29/84), (55253121792469/160000000000000), (1/8), (70115661/500000000), (3803811253/2000000000), (-4003121792469/19019056264000), 2⟩],
   [⟨5, (29/84), (55253121792469/160000000000000), (5/32), (13425471/78125000), (3803811253/2000000000), (-3690621792469/19019056264000), 2⟩],
   (-20561191849874667423794294519148051880000/32628192064421193700130328221440416800953)⟩

theorem checked2 : input2.check 16 strip290Cell2 strip290Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨6, (29/84), (83/240), (-27/32), (-4155216211/5000000000), (19025567593/10000000000), (-1414062500/7134587847), 2⟩],
   [⟨6, (29/84), (83/240), (-13/16), (-249459607/312500000), (19025567593/10000000000), (-1296875000/7134587847), 2⟩],
   (-705490287156630795209136218825019189/1224764924265920437400000000000000000)⟩

theorem checked3 : input3.check 16 strip290Cell3 strip290Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨6, (83/240), (97/280), (-27/32), (-2078395607/2500000000), (4758317101/2500000000), (-67656250/333082197), 2⟩],
   [⟨6, (83/240), (97/280), (-13/16), (-1996676589/2500000000), (4758317101/2500000000), (-62187500/333082197), 2⟩],
   (-2082817707997435974068248433112151/3520343666969886767000000000000000)⟩

theorem checked4 : input4.check 16 strip290Cell4 strip290Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨6, (29/84), (97/280), (-13/16), (-8087630117/10000000000), (4758317101/2500000000), (-62187500/333082197), 2⟩],
   [⟨6, (29/84), (97/280), (-3/4), (-7430137597/10000000000), (4758317101/2500000000), (-51250000/333082197), 2⟩],
   (-3355245548437343750/7152800189575757189)⟩

theorem checked5 : input5.check 16 strip290Cell5 strip290Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨6, (29/84), (97/280), (-3/4), (-7430137597/10000000000), (4758317101/2500000000), (-51250000/333082197), 2⟩],
   [⟨6, (29/84), (97/280), (-1/2), (-74592109/156250000), (4758317101/2500000000), (-2500000/111027399), 2⟩],
   (-293423594765000000/7152800189575757189)⟩

theorem checked6 : input6.check 16 strip290Cell6 strip290Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (29/84), (97/280), (-1/2), (-74592109/156250000), (4758317101/2500000000), (-2500000/111027399), 2⟩],
   [⟨6, (29/84), (97/280), 0, (515277701/10000000000), (4758317101/2500000000), (32000000000000000000000/133232878828033308219707), 3⟩],
   (157736353112647309287/473960078030312500000)⟩

theorem checked7 : input7.check 16 strip290Cell7 strip290Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip290Box1.domain 16)
  | 2 => some ⟨strip290Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip290Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip290Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip290Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip290Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip290Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip290Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip290
