module

public import Step15.CountPlacement.Strip276

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip276

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (23/70), (277/840), 0, (171279919/10000000000), (9103961863/5000000000), (39062500000000000000/1327661105118690806751), 2⟩],
   [⟨5, (23/70), (277/840), (1/4), (67852327/250000000), (9103961863/5000000000), (664062500000000000000/3982983315356072420253), 2⟩],
   (448818750000/725341390991)⟩

theorem checked11 : input11.check 15 strip276Cell11 strip276Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨5, (23/70), (277/840), (1/4), (67852327/250000000), (9103961863/5000000000), (664062500000000000000/3982983315356072420253), 2⟩],
   [⟨5, (23/70), (277/840), (1/2), (5199447181/10000000000), (9103961863/5000000000), (1210937500000000000000/3982983315356072420253), 3⟩],
   (797900000000/725341390991)⟩

theorem checked12 : input12.check 15 strip276Cell12 strip276Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (23/70), (277/840), (-1/2), (-36228771/100000000), (9103961863/5000000000), (1210937500000000000000/3982983315356072420253), 3⟩],
   [⟨6, (23/70), (277/840), 0, (510361657/2500000000), (9103961863/5000000000), (2304687500000000000000/3982983315356072420253), 4⟩],
   (9714028025747329/8289615897040000)⟩

theorem checked13 : input13.check 15 strip276Cell13 strip276Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip276Box2.domain 15)
  | 11 => some ⟨strip276Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip276Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip276Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip276Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip276
