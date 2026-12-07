module

public import Seventeen.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip257

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0],
   [⟨4, (257/840), (43/140), (1/4), (3330147217/10000000000), (9510131547/5000000000), (-68000000000000000000000/133141841633192598618643), 3⟩],
   [⟨4, (257/840), (43/140), (1/2), (1488782991/2500000000), (9510131547/5000000000), (-50500000000000000000000/133141841633192598618643), 3⟩],
   (-6646291050456606306118144905254567/5366527045552374796875000000000000)⟩

theorem checked0 : input0.check 17 strip257Cell0 strip257Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (257/840), (43/140), (-1/2), (-480987593/1000000000), (9510131547/5000000000), (-50500000000000000000000/133141841633192598618643), 3⟩],
   [⟨5, (257/840), (43/140), 0, (89773607/10000000000), (9510131547/5000000000), (-15500000000000000000000/133141841633192598618643), 2⟩],
   (-550232978788148515308099/887265804864659299750000)⟩

theorem checked1 : input1.check 17 strip257Cell1 strip257Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip257Box0.domain 17)
  | 0 => some ⟨strip257Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip257Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip257Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip257
