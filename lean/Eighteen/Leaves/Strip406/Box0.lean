module

public import Eighteen.CountPlacement.Strip406

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip406

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨8, (29/60), (271/560), 0, 0, (21202242253/10000000000), (-6218750000000000000000/18551961969571743862149), 2⟩, ⟨8, (271/560), (407/840), 0, 0, (5300759837/2500000000), (-50500000000000000000000/148421275418804567891733), 2⟩],
   [⟨8, (29/60), (407/840), (1/2), (2588580187/5000000000), (5300759837/2500000000), (-15500000000000000000000/148421275418804567891733), 2⟩],
   (-719429320948611026648698914327/2273718987739477343750000000000)⟩

theorem checked0 : input0.check 18 strip406Cell0 strip406Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨9, (29/60), (407/840), (-1/2), (-2509607337/5000000000), (5300759837/2500000000), (-15500000000000000000000/148421275418804567891733), 2⟩],
   [⟨9, (29/60), (407/840), 0, (45840037/5000000000), (5300759837/2500000000), (121875000000000000000/927632971553362724573), 2⟩],
   (151593188438908071/362298555125000000)⟩

theorem checked1 : input1.check 18 strip406Cell1 strip406Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip406Box0.domain 18)
  | 0 => some ⟨strip406Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip406Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip406Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip406
