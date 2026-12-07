module

public import Step15.CountPlacement.Strip324

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip324

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(17/16),
   [(-1/4), (5273/4096)],
   [⟨5, (27/70), (65/168), 0, (12922059/2500000000), (377260759/200000000), (-11250000000000000000000/26408253124853863800859), 3⟩],
   [⟨5, (27/70), (65/168), (1/2), (2600908243/5000000000), (377260759/200000000), (-4250000000000000000000/26408253124853863800859), 2⟩],
   (-70604347707712926622870242659964297/152499155207953716140000000000000000)⟩

theorem checked1 : input1.check 15 strip324Cell1 strip324Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (27/70), (65/168), (-1/2), (-2514687679/5000000000), (377260759/200000000), (-4250000000000000000000/26408253124853863800859), 2⟩],
   [⟨6, (27/70), (65/168), 0, (26236507/2500000000), (377260759/200000000), (13427734375000000000/128946548487709272789), 2⟩],
   (1870440632615056187/5382214357680000000)⟩

theorem checked2 : input2.check 15 strip324Cell2 strip324Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (966511366755321/2500000000000000), (65/168), 0, (117695551/5000000000), (377260759/200000000), (13427734375000000000/128946548487709272789), 2⟩],
   [⟨6, (966511366755321/2500000000000000), (65/168), (1/2), (2612845727/5000000000), (377260759/200000000), (15869140625000000000/42982182829236424263), 3⟩],
   (417509069780146470312500000000000000000/1202929101579491950579933922519143131081)⟩

theorem checked3 : input3.check 15 strip324Cell3 strip324Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip324Box1.domain 15)
  | 1 => some ⟨strip324Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip324Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip324Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip324Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip324
