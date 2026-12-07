module

public import Step15.CountPlacement.Strip269

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip269

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (269/840), (3760330871761/11718750000000), (-1/2), (-4735860691/10000000000), (18079681437/10000000000), (-3132235158540800000000/18079681433064037668311), 2⟩],
   [⟨5, (269/840), (3760330871761/11718750000000), 0, (16910851/400000000), (18079681437/10000000000), (3242647294200000000/31388335828023765917), 2⟩],
   (767978750000/1990676985379)⟩

theorem checked17 : input17.check 15 strip269Cell17 strip269Box3.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (269/840), (9/28), 0, (330447299/10000000000), (18087796089/10000000000), (390625000000000000000/3956705395187069752227), 2⟩],
   [⟨5, (269/840), (9/28), (1/4), (575547743/2000000000), (18087796089/10000000000), (312500000000000000000/1318901798395689917409), 3⟩],
   (1745406250000/1990676985379)⟩

theorem checked18 : input18.check 15 strip269Cell18 strip269Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨5, (269/840), (9/28), (1/4), (575547743/2000000000), (18087796089/10000000000), (312500000000000000000/1318901798395689917409), 3⟩],
   [⟨5, (269/840), (9/28), (1/2), (1335772413/2500000000), (18087796089/10000000000), (1484375000000000000000/3956705395187069752227), 3⟩],
   (8165195175821593/6220865579309375)⟩

theorem checked19 : input19.check 15 strip269Cell19 strip269Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip269Box3.domain 15)
  | 17 => some ⟨strip269Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip269Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip269Cell19, input19.certify checked19⟩
  | _ => none

theorem covers3 : strip269Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip269
