module

public import Seventeen.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip253

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨4, (253/840), (127/420), (1/4), (160561521/500000000), (4734246313/2500000000), (-8500000000000000000000/18076213193523026728599), 3⟩],
   [⟨4, (253/840), (127/420), (1/2), (728065303/1250000000), (4734246313/2500000000), (-67250000000000000000000/198838345128753294014589), 2⟩],
   (-353817564442192627088842387624389602319/319777384210137258478906250000000000000)⟩

theorem checked0 : input0.check 17 strip253Cell0 strip253Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (253/840), (127/420), (-1/2), (-2402958887/5000000000), (4734246313/2500000000), (-67250000000000000000000/198838345128753294014589), 2⟩],
   [⟨5, (253/840), (127/420), 0, (141499857/10000000000), (4734246313/2500000000), (-14750000000000000000000/198838345128753294014589), 2⟩],
   (-207822430589605919879095773/327452041431180552682400000)⟩

theorem checked1 : input1.check 17 strip253Cell1 strip253Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip253Box0.domain 17)
  | 0 => some ⟨strip253Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip253Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip253Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip253
