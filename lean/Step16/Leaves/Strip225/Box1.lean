module

public import Step16.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip225

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (15/56), (858107332924057/3200000000000000), (-3/4), (-102942017/156250000), (2215003037/1250000000), (-208107332924057/354400485840000), 3⟩],
   [⟨4, (15/56), (858107332924057/3200000000000000), (-1/2), (-273286091/625000000), (2215003037/1250000000), (-52702444308019/118133495280000), 3⟩],
   (-55297491494258530051449262829342860697600/37693276087393400676365565137855609062069)⟩

theorem checked2 : input2.check 16 strip225Cell2 strip225Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (15/56), (113/420), (-1/2), (-4516406127/10000000000), (8869295299/5000000000), (-42250000000/93127600629), 3⟩],
   [⟨4, (15/56), (113/420), (-3/8), (-838907663/2500000000), (8869295299/5000000000), (-35687500000/93127600629), 3⟩],
   (-171650993438986994251502439171517500381/139550447409682638725000000000000000000)⟩

theorem checked3 : input3.check 16 strip225Cell3 strip225Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (113/420), (-3/8), (-838907663/2500000000), (8869295299/5000000000), (-35687500000/93127600629), 3⟩],
   [⟨4, (15/56), (113/420), (-1/4), (-2163095817/10000000000), (8869295299/5000000000), (-29125000000/93127600629), 2⟩],
   (-5727524332110000000/5582017896387305549)⟩

theorem checked4 : input4.check 16 strip225Cell4 strip225Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (113/420), (-1/4), (-2163095817/10000000000), (8869295299/5000000000), (-29125000000/93127600629), 2⟩],
   [⟨4, (15/56), (113/420), 0, (11822067/400000000), (8869295299/5000000000), (-16000000000/93127600629), 2⟩],
   (-5579792094143653201688887/7929002693731968109375000)⟩

theorem checked5 : input5.check 16 strip225Cell5 strip225Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip225Box1.domain 16)
  | 2 => some ⟨strip225Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip225Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip225Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip225Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip225Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip225
