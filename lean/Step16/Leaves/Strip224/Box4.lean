module

public import Step16.CountPlacement.Strip224

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip224

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨5, (4/15), (15/56), (-5/8), (-2658369169/5000000000), (17713709669/10000000000), (3125000000000000000000/61997983852015499495963), 2⟩],
   [⟨5, (4/15), (15/56), (-1/2), (-3873344863/10000000000), (17713709669/10000000000), (7500000000000000000000/61997983852015499495963), 2⟩],
   (26181093750/48643830257)⟩

theorem checked14 : input14.check 16 strip224Cell14 strip224Box4.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨5, (4/15), (15/56), (-1/2), (-3873344863/10000000000), (17713709669/10000000000), (7500000000000000000000/61997983852015499495963), 2⟩],
   [⟨5, (4/15), (15/56), (-1/4), (-1030291649/10000000000), (17713709669/10000000000), (16250000000000000000000/61997983852015499495963), 3⟩],
   (54232265625/48643830257)⟩

theorem checked15 : input15.check 16 strip224Cell15 strip224Box4.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(43/64),
   [2],
   [⟨5, (4/15), (15/56), (-1/4), (-1030291649/10000000000), (17713709669/10000000000), (16250000000000000000000/61997983852015499495963), 3⟩],
   [⟨5, (4/15), (15/56), 0, (5319297/31250000), (17713709669/10000000000), (25000000000000000000000/61997983852015499495963), 3⟩],
   (49130484423979094271/31132051364480000000)⟩

theorem checked16 : input16.check 16 strip224Cell16 strip224Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip224Box4.domain 16)
  | 14 => some ⟨strip224Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip224Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip224Cell16, input16.certify checked16⟩
  | _ => none

theorem covers4 : strip224Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip224
