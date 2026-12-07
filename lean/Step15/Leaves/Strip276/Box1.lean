module

public import Step15.CountPlacement.Strip276

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip276

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (23/70), (277/840), (-1/2), (-2449535319/5000000000), (9103961863/5000000000), (-3125000000000000000000/12745546606425052516481), 2⟩],
   [⟨5, (23/70), (277/840), (-3/8), (-3648463007/10000000000), (9103961863/5000000000), (-2250000000000000000000/12745546606425052516481), 2⟩],
   (-98280253671086427051275475243806326383/188666511187199772232000000000000000000)⟩

theorem checked6 : input6.check 15 strip276Cell6 strip276Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/70), (277/840), (-3/8), (-3648463007/10000000000), (9103961863/5000000000), (-2250000000000000000000/12745546606425052516481), 2⟩],
   [⟨5, (23/70), (277/840), (-1/4), (-595653209/2500000000), (9103961863/5000000000), (-125000000000000000000/1158686055129550228771), 2⟩],
   (-167155548328125000000/542416219663199345167)⟩

theorem checked7 : input7.check 15 strip276Cell7 strip276Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/70), (277/840), (-1/4), (-595653209/2500000000), (9103961863/5000000000), (-125000000000000000000/1158686055129550228771), 2⟩],
   [⟨5, (23/70), (277/840), 0, (171279919/10000000000), (9103961863/5000000000), (39062500000000000000/1327661105118690806751), 2⟩],
   (99737500000/725341390991)⟩

theorem checked8 : input8.check 15 strip276Cell8 strip276Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/70), (277/840), 0, (171279919/10000000000), (9103961863/5000000000), (39062500000000000000/1327661105118690806751), 2⟩],
   [⟨5, (23/70), (277/840), (1/8), (36174123/250000000), (9103961863/5000000000), (390625000000000000000/3982983315356072420253), 2⟩],
   (33689622540074963/90104520620000000)⟩

theorem checked9 : input9.check 15 strip276Cell9 strip276Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (821795804886923/2500000000000000), (277/840), (1/8), (734419097/5000000000), (9103961863/5000000000), (390625000000000000000/3982983315356072420253), 2⟩],
   [⟨5, (821795804886923/2500000000000000), (277/840), (3/16), (1051920903/5000000000), (9103961863/5000000000), (58593750000000000000/442553701706230268917), 2⟩],
   (697419821448124414062500000000000000/1865921454552212438299289081544788089)⟩

theorem checked10 : input10.check 15 strip276Cell10 strip276Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip276Box1.domain 15)
  | 6 => some ⟨strip276Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip276Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip276Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip276Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip276Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip276Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip276
