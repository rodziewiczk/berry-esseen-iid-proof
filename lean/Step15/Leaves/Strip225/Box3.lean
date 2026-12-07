module

public import Step15.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip225

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨4, (15/56), (113/420), (-1/2), (-1142841149/2500000000), (4293829123/2500000000), (-12500000000000000000000/40075738478703726440467), 3⟩],
   [⟨4, (15/56), (113/420), (-1/4), (-2094298727/10000000000), (4293829123/2500000000), (-20000000000000000000000/120227215436111179321401), 2⟩],
   (-1052964731344455262127802105985670919/1956283342571870087500000000000000000)⟩

theorem checked23 : input23.check 15 strip225Cell23 strip225Box3.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨4, (15/56), (113/420), (-1/4), (-2094298727/10000000000), (4293829123/2500000000), (-20000000000000000000000/120227215436111179321401), 2⟩],
   [⟨4, (15/56), (113/420), 0, (443297921/10000000000), (4293829123/2500000000), (-2500000000000000000000/120227215436111179321401), 2⟩],
   (-5670558093750000/156502667405749607)⟩

theorem checked24 : input24.check 15 strip225Cell24 strip225Box3.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨4, (15/56), (113/420), 0, (443297921/10000000000), (4293829123/2500000000), (-2500000000000000000000/120227215436111179321401), 2⟩],
   [⟨4, (15/56), (113/420), (1/8), (859085563/5000000000), (4293829123/2500000000), (3906250000000000000/75142009664533190799), 2⟩],
   (44682400000/181565524097)⟩

theorem checked25 : input25.check 15 strip225Cell25 strip225Box3.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨4, (15/56), (113/420), (1/8), (859085563/5000000000), (4293829123/2500000000), (3906250000000000000/75142009664533190799), 2⟩],
   [⟨4, (15/56), (113/420), (3/16), (2354222649/10000000000), (4293829123/2500000000), (6640625000000000000/75142009664533190799), 2⟩],
   (212241400000/544696572291)⟩

theorem checked26 : input26.check 15 strip225Cell26 strip225Box3.domain := by decide +kernel

def input27 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (15/56), (113/420), (-13/16), (-7075056709/10000000000), (4293829123/2500000000), (6640625000000000000/75142009664533190799), 2⟩],
   [⟨5, (15/56), (113/420), (-3/4), (-1257469573/2000000000), (4293829123/2500000000), (3125000000000000000/25047336554844396933), 2⟩],
   (2260321443625951209/5673922628031250000)⟩

theorem checked27 : input27.check 15 strip225Cell27 strip225Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip225Box3.domain 15)
  | 23 => some ⟨strip225Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip225Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip225Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip225Cell26, input26.certify checked26⟩
  | 27 => some ⟨strip225Cell27, input27.certify checked27⟩
  | _ => none

theorem covers3 : strip225Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip225
