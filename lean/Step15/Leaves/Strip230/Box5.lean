module

public import Step15.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip230

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (23/84), (461/1680), (-3/4), (-6411026937/10000000000), (3456357521/2000000000), (97656250000000000000/1260130346351381519553), 2⟩],
   [⟨5, (23/84), (461/1680), (-11/16), (-2824569883/5000000000), (3456357521/2000000000), (39062500000000000000/343671912641285868969), 2⟩],
   (62834625/136003282)⟩

theorem checked20 : input20.check 15 strip230Cell20 strip230Box5.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (461/1680), (11/40), (-3/4), (-3216848281/5000000000), (8646711803/5000000000), (1562500000000000000/21616779507519968559), 2⟩],
   [⟨5, (461/1680), (11/40), (-11/16), (-5673973719/10000000000), (8646711803/5000000000), (781250000000000000/7205593169173322853), 2⟩],
   (276472350000000/626884704347687)⟩

theorem checked21 : input21.check 15 strip230Cell21 strip230Box5.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (23/84), (11/40), (-11/16), (-5771183521/10000000000), (8646711803/5000000000), (781250000000000000/7205593169173322853), 2⟩],
   [⟨5, (23/84), (11/40), (-5/8), (-250620881/500000000), (8646711803/5000000000), (3125000000000000000/21616779507519968559), 2⟩],
   (942519375/1564037743)⟩

theorem checked22 : input22.check 15 strip230Cell22 strip230Box5.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (23/84), (11/40), (-5/8), (-250620881/500000000), (8646711803/5000000000), (3125000000000000000/21616779507519968559), 2⟩],
   [⟨5, (23/84), (11/40), (-1/2), (-3507705827/10000000000), (8646711803/5000000000), (1562500000000000000/7205593169173322853), 3⟩],
   (1382361750/1564037743)⟩

theorem checked23 : input23.check 15 strip230Cell23 strip230Box5.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(41/64),
   [(7/4)],
   [⟨5, (23/84), (11/40), (-1/2), (-3507705827/10000000000), (8646711803/5000000000), (1562500000000000000/7205593169173322853), 3⟩],
   [⟨5, (23/84), (11/40), 0, (439138889/2000000000), (8646711803/5000000000), (10937500000000000000/21616779507519968559), 4⟩],
   (127830572886062558799/78201887150000000000)⟩

theorem checked24 : input24.check 15 strip230Cell24 strip230Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip230Box5.domain 15)
  | 20 => some ⟨strip230Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip230Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip230Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip230Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip230Cell24, input24.certify checked24⟩
  | _ => none

theorem covers5 : strip230Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip230
