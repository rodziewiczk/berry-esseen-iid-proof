module

public import Eighteen.CountPlacement.Strip287

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip287

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨5, (41/120), (12/35), (1/4), (300024963/1000000000), (20138297357/10000000000), (-21500000000000000000000/46989360494100562140477), 3⟩],
   [⟨5, (41/120), (12/35), (1/2), (5630159689/10000000000), (20138297357/10000000000), (-47000000000000000000000/140968081482301686421431), 2⟩],
   (-287153251570291958807633270154019897803/266787929205317930365000000000000000000)⟩

theorem checked0 : input0.check 18 strip287Cell0 strip287Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (41/120), (12/35), (-1/2), (-4997311537/10000000000), (20138297357/10000000000), (-47000000000000000000000/140968081482301686421431), 2⟩],
   [⟨6, (41/120), (115/336), 0, 0, (2516239903/1250000000), (-625000000000000000000/7828301919328660708547), 2⟩, ⟨6, (115/336), (12/35), 0, 0, (20138297357/10000000000), (-4000000000000000000000/46989360494100562140477), 2⟩],
   (-13453004812500000000/53357585841063586073)⟩

theorem checked1 : input1.check 18 strip287Cell1 strip287Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (41/120), (115/336), 0, 0, (2516239903/1250000000), (-625000000000000000000/7828301919328660708547), 2⟩, ⟨6, (115/336), (12/35), 0, 0, (20138297357/10000000000), (-4000000000000000000000/46989360494100562140477), 2⟩],
   [⟨6, (41/120), (12/35), (1/4), (77315931/312500000), (20138297357/10000000000), (195312500000000000/5005968803694367817), 2⟩],
   (1454400000/7778002457)⟩

theorem checked2 : input2.check 18 strip287Cell2 strip287Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨6, (41/120), (12/35), (1/4), (77315931/312500000), (20138297357/10000000000), (195312500000000000/5005968803694367817), 2⟩],
   [⟨6, (41/120), (12/35), (1/2), (4990019671/10000000000), (20138297357/10000000000), (8984375000000000000/55065656840638045987), 2⟩],
   (5090400000/7778002457)⟩

theorem checked3 : input3.check 18 strip287Cell3 strip287Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (41/120), (12/35), (-1/2), (-4391299029/10000000000), (20138297357/10000000000), (8984375000000000000/55065656840638045987), 2⟩],
   [⟨7, (41/120), (12/35), 0, (1049485661/10000000000), (20138297357/10000000000), (22656250000000000000/55065656840638045987), 3⟩],
   (127534522122268641/121531288390625000)⟩

theorem checked4 : input4.check 18 strip287Cell4 strip287Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip287Box0.domain 18)
  | 0 => some ⟨strip287Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip287Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip287Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip287Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip287Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip287Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip287
