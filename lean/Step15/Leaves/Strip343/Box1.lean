module

public import Step15.CountPlacement.Strip343

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip343

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (49/120), (1373/3360), 0, 0, (19038843077/10000000000), (-566406250000000000000/8329493845251574673041), 2⟩, ⟨6, (1373/3360), (229/560), 0, 0, (19040981917/10000000000), (-937500000000000000000/13328687340095226078511), 2⟩, ⟨6, (229/560), (275/672), 0, 0, (19043113539/10000000000), (-9687500000000000000000/133301794770303508916077), 2⟩, ⟨6, (275/672), (43/105), 0, 0, (19045237947/10000000000), (-2500000000000000000000/33329166401242013934527), 2⟩],
   [⟨6, (49/120), (43/105), (1/2), (1232534623/2500000000), (19045237947/10000000000), (781250000000000000000/4166145801003542543019), 2⟩],
   (5385825000000/8550084392143)⟩

theorem checked3 : input3.check 15 strip343Cell3 strip343Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨7, (49/120), (43/105), (-1/2), (-177752487/400000000), (19045237947/10000000000), (781250000000000000000/4166145801003542543019), 2⟩],
   [⟨7, (49/120), (43/105), 0, (979964607/10000000000), (19045237947/10000000000), (625000000000000000000/1388715267001180847673), 3⟩],
   (5958400796069532453/8550084392143000000)⟩

theorem checked4 : input4.check 15 strip343Cell4 strip343Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip343Box1.domain 15)
  | 3 => some ⟨strip343Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip343Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip343Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip343
