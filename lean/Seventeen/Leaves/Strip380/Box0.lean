module

public import Seventeen.CountPlacement.Strip380

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip380

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (19/42), (761/1680), 0, 0, (5131038481/2500000000), (-26750000000000000000/78364951341458302899), 2⟩, ⟨7, (761/1680), (127/280), 0, 0, (10263228771/5000000000), (-49750000000000000000000/143685202772887101920671), 2⟩],
   [⟨7, (19/42), (127/280), (1/2), (2554374297/5000000000), (10263228771/5000000000), (-14750000000000000000000/143685202772887101920671), 2⟩],
   (-2647677682945851660555605420470144577/8864796742600789632421875000000000000)⟩

theorem checked0 : input0.check 17 strip380Cell0 strip380Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (19/42), (127/280), (-1/2), (-5052580309/10000000000), (10263228771/5000000000), (-14750000000000000000000/143685202772887101920671), 2⟩],
   [⟨8, (19/42), (127/280), 0, (79320517/10000000000), (10263228771/5000000000), (1012500000000000000000/7184260140089184504023), 2⟩],
   (1089133500000/2175068130133)⟩

theorem checked1 : input1.check 17 strip380Cell1 strip380Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (19/42), (127/280), 0, (79320517/10000000000), (10263228771/5000000000), (1012500000000000000000/7184260140089184504023), 2⟩],
   [⟨8, (19/42), (127/280), (1/2), (5031856143/10000000000), (10263228771/5000000000), (2762500000000000000000/7184260140089184504023), 3⟩],
   (37104617091299611707/67970879066656250000)⟩

theorem checked2 : input2.check 17 strip380Cell2 strip380Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip380Box0.domain 17)
  | 0 => some ⟨strip380Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip380Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip380Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip380Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip380
