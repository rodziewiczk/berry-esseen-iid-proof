module

public import Seventeen.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip279

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (93/280), (1/3), (-3/4), (-7429180247/10000000000), (19436506317/10000000000), (-12500000000000000000000/58309518937183665803157), 2⟩],
   [⟨6, (93/280), (1/3), (-1/2), (-2420482537/5000000000), (19436506317/10000000000), (-5000000000000000000000/58309518937183665803157), 2⟩],
   (-11880816690582470849576902376563202877/46341667959711457102000000000000000000)⟩

theorem checked10 : input10.check 17 strip279Cell10 strip279Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (93/280), (1/3), (-1/2), (-2420482537/5000000000), (19436506317/10000000000), (-5000000000000000000000/58309518937183665803157), 2⟩],
   [⟨6, (93/280), (1/3), 0, (377726647/10000000000), (19436506317/10000000000), (625000000000000000000/3644344934347945300977), 2⟩],
   (256903476572901823/775648367945000000)⟩

theorem checked11 : input11.check 17 strip279Cell11 strip279Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip279Box1.domain 17)
  | 10 => some ⟨strip279Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip279Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip279Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip279
