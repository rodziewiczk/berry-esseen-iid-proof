module

public import Step16.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip244

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (61/210), (7/24), (-1/2), (-540090287/1250000000), (9090593429/5000000000), (-625000000/973992153), 4⟩],
   [⟨4, (61/210), (7/24), 0, (265683429/10000000000), (9090593429/5000000000), (-2500000000/6817945071), 3⟩],
   (-70422449485340778286680595371454083/61307828457709091860000000000000000)⟩

theorem checked5 : input5.check 16 strip244Cell5 strip244Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (61/210), (7/24), 0, (265683429/10000000000), (9090593429/5000000000), (-2500000000/6817945071), 3⟩],
   [⟨4, (61/210), (7/24), (1/8), (748012863/5000000000), (9090593429/5000000000), (-2031250000/6817945071), 2⟩],
   (-2920384810800000000/3065391422885454593)⟩

theorem checked6 : input6.check 16 strip244Cell6 strip244Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (61/210), (163/560), (1/8), (1596768847/10000000000), (2271281863/1250000000), (-372500000/1271917843), 2⟩],
   [⟨4, (61/210), (163/560), (5/32), (1909182431/10000000000), (2271281863/1250000000), (-350625000/1271917843), 2⟩],
   (-808166236328125/877692676267293)⟩

theorem checked7 : input7.check 16 strip244Cell7 strip244Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (61/210), (163/560), (5/32), (1909182431/10000000000), (2271281863/1250000000), (-350625000/1271917843), 2⟩],
   [⟨4, (61/210), (163/560), (3/16), (2223080657/10000000000), (2271281863/1250000000), (-328750000/1271917843), 2⟩],
   (-11786862964732421875/13600725711437972328)⟩

theorem checked8 : input8.check 16 strip244Cell8 strip244Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (163/560), (7/24), (1/8), (399913469/2500000000), (9090593429/5000000000), (-2031250000/6817945071), 2⟩],
   [⟨4, (163/560), (7/24), (3/16), (2225884621/10000000000), (9090593429/5000000000), (-1796875000/6817945071), 2⟩],
   (-1167816983209350000000/1331305666888192296427)⟩

theorem checked9 : input9.check 16 strip244Cell9 strip244Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (61/210), (163/560), (-13/16), (-3868719201/5000000000), (2271281863/1250000000), (-328750000/1271917843), 2⟩],
   [⟨5, (61/210), (163/560), (-3/4), (-7094311751/10000000000), (2271281863/1250000000), (-285000000/1271917843), 2⟩],
   (-1279311888488281250/1700090713929746541)⟩

theorem checked10 : input10.check 16 strip244Cell10 strip244Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (163/560), (7/24), (-13/16), (-7741114023/10000000000), (9090593429/5000000000), (-1796875000/6817945071), 2⟩],
   [⟨5, (163/560), (7/24), (-3/4), (-1419963079/2000000000), (9090593429/5000000000), (-1562500000/6817945071), 2⟩],
   (-1022641151369850000000/1331305666888192296427)⟩

theorem checked11 : input11.check 16 strip244Cell11 strip244Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (61/210), (7/24), (-3/4), (-1799827447/2500000000), (9090593429/5000000000), (-1562500000/6817945071), 2⟩],
   [⟨5, (61/210), (7/24), (-1/2), (-2294072689/5000000000), (9090593429/5000000000), (-625000000/6817945071), 2⟩],
   (-1177180691336780057036307/1751652241648831196000000)⟩

theorem checked12 : input12.check 16 strip244Cell12 strip244Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip244Box1.domain 16)
  | 5 => some ⟨strip244Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip244Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip244Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip244Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip244Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip244Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip244Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip244Cell12, input12.certify checked12⟩
  | _ => none

theorem covers1 : strip244Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip244
