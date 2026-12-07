module

public import Step15.CountPlacement.Strip374

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip374

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (187/420), (107/240), 0, 0, (19250946947/10000000000), (-859375000000000000000/2406368368231004365687), 2⟩, ⟨6, (107/240), (25/56), 0, 0, (9626722613/5000000000), (-16250000000000000000000/44924705525873730175423), 2⟩],
   [⟨6, (187/420), (25/56), (1/2), (5146970463/10000000000), (9626722613/5000000000), (-13750000000000000000000/134774116577621190526269), 2⟩],
   (-110916528330694777899154036536464207091/399710095227924820150900000000000000000)⟩

theorem checked0 : input0.check 15 strip374Cell0 strip374Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (187/420), (25/56), (-1/2), (-100241131/200000000), (9626722613/5000000000), (-13750000000000000000000/134774116577621190526269), 2⟩],
   [⟨7, (187/420), (25/56), 0, (72602743/5000000000), (9626722613/5000000000), (332031250000000000000/2105845571949482382453), 2⟩],
   (187692675810312972789/541361054695505000000)⟩

theorem checked1 : input1.check 15 strip374Cell1 strip374Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip374Box0.domain 15)
  | 0 => some ⟨strip374Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip374Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip374Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip374
