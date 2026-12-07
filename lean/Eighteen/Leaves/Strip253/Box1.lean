module

public import Eighteen.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip253

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (253/840), (127/420), 0, (43240291/5000000000), (9742998533/5000000000), (-15500000000000000000000/68200989723324450758241), 2⟩],
   [⟨5, (253/840), (127/420), (1/8), (333467487/2500000000), (9742998533/5000000000), (-11125000000000000000000/68200989723324450758241), 2⟩],
   (-3154062559719125646869781386562501771/5583612318634150136600000000000000000)⟩

theorem checked5 : input5.check 18 strip253Cell5 strip253Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (253/840), (169/560), (1/8), (1448047647/10000000000), (19475111669/10000000000), (-21500000000000000000000/136325781658092010460553), 2⟩],
   [⟨5, (253/840), (169/560), (3/16), (519455059/2500000000), (19475111669/10000000000), (-17125000000000000000000/136325781658092010460553), 2⟩],
   (-24143878441242000000000/53850932220329657333657)⟩

theorem checked6 : input6.check 18 strip253Cell6 strip253Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (169/560), (127/420), (1/8), (723163397/5000000000), (9742998533/5000000000), (-11125000000000000000000/68200989723324450758241), 2⟩],
   [⟨5, (169/560), (127/420), (3/16), (2076014511/10000000000), (9742998533/5000000000), (-8937500000000000000000/68200989723324450758241), 2⟩],
   (-133628659817500000000/285705063034711171501)⟩

theorem checked7 : input7.check 18 strip253Cell7 strip253Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨6, (253/840), (127/420), (-13/16), (-3949076251/5000000000), (9742998533/5000000000), (-8937500000000000000000/68200989723324450758241), 2⟩],
   [⟨6, (253/840), (127/420), (-3/4), (-3610916361/5000000000), (9742998533/5000000000), (-250000000000000000000/2525962582345350028083), 2⟩],
   (-19223053555500000000/58374128785720660519)⟩

theorem checked8 : input8.check 18 strip253Cell8 strip253Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(61/64),
   [0],
   [⟨5, (253/840), (127/420), (1/4), (1297187987/5000000000), (9742998533/5000000000), (-250000000000000000000/2525962582345350028083), 2⟩],
   [⟨5, (253/840), (127/420), (1/2), (320892193/625000000), (9742998533/5000000000), (10000000000000000000/341004948690948841453), 2⟩],
   (10053540000000/61939252861471)⟩

theorem checked9 : input9.check 18 strip253Cell9 strip253Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨6, (253/840), (127/420), (-1/2), (-4502001563/10000000000), (9742998533/5000000000), (10000000000000000000/341004948690948841453), 2⟩],
   [⟨6, (253/840), (127/420), 0, (53770321/625000000), (9742998533/5000000000), (97500000000000000000/341004948690948841453), 3⟩],
   (23396882635940859423/74057802334367500000)⟩

theorem checked10 : input10.check 18 strip253Cell10 strip253Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip253Box1.domain 18)
  | 5 => some ⟨strip253Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip253Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip253Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip253Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip253Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip253Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip253Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip253
