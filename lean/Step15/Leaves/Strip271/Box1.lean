module

public import Step15.CountPlacement.Strip271

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip271

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (271/840), (34/105), 0, (60560987/2000000000), (18122786049/10000000000), (-15000000000000000000000/31714875579123798750241), 3⟩],
   [⟨4, (271/840), (34/105), (1/8), (305891127/2000000000), (18122786049/10000000000), (-12812500000000000000000/31714875579123798750241), 3⟩],
   (-22927773702639415947635448562010769891/19590913913614629632750000000000000000)⟩

theorem checked5 : input5.check 15 strip271Cell5 strip271Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (271/840), (181/560), (1/8), (1622653563/10000000000), (3622817781/2000000000), (-50625000000000000000000/126798622306455681890707), 3⟩],
   [⟨4, (271/840), (181/560), (3/16), (112536477/500000000), (3622817781/2000000000), (-46250000000000000000000/126798622306455681890707), 3⟩],
   (-21695184264954375000000/20033667107709028869409)⟩

theorem checked6 : input6.check 15 strip271Cell6 strip271Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (181/560), (34/105), (1/8), (325957507/2000000000), (18122786049/10000000000), (-12812500000000000000000/31714875579123798750241), 3⟩],
   [⟨4, (181/560), (34/105), (3/16), (564464939/2500000000), (18122786049/10000000000), (-11718750000000000000000/31714875579123798750241), 3⟩],
   (-38139001384804687500/34861888950253892131)⟩

theorem checked7 : input7.check 15 strip271Cell7 strip271Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (271/840), (34/105), (-13/16), (-7942278789/10000000000), (18122786049/10000000000), (-11718750000000000000000/31714875579123798750241), 3⟩],
   [⟨5, (271/840), (34/105), (-3/4), (-7336567077/10000000000), (18122786049/10000000000), (-10625000000000000000000/31714875579123798750241), 3⟩],
   (-14103283051142578125/14247937391719730642)⟩

theorem checked8 : input8.check 15 strip271Cell8 strip271Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (271/840), (34/105), (-3/4), (-7336567077/10000000000), (18122786049/10000000000), (-10625000000000000000000/31714875579123798750241), 3⟩],
   [⟨5, (271/840), (34/105), (-1/2), (-969999401/2000000000), (18122786049/10000000000), (-6250000000000000000000/31714875579123798750241), 2⟩],
   (-154286161269292128557209239/250763698094267259299200000)⟩

theorem checked9 : input9.check 15 strip271Cell9 strip271Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip271Box1.domain 15)
  | 5 => some ⟨strip271Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip271Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip271Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip271Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip271Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip271Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip271
