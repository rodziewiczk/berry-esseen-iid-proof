module

public import Seventeen.CountPlacement.Strip395

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip395

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (79/168), (33/70), (-1/2), (-2545099887/5000000000), (20581842603/10000000000), (-12000000000000000000000/48024299396236195716607), 2⟩],
   [⟨8, (79/168), (113/240), 0, 0, (20580423209/10000000000), (-62500000000000000000/30870634810359008238453), 2⟩, ⟨8, (113/240), (33/70), 0, 0, (20581842603/10000000000), (-1000000000000000000000/144072898188708587149821), 2⟩],
   (424200000/44421096427)⟩

theorem checked0 : input0.check 17 strip395Cell0 strip395Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (79/168), (113/240), 0, 0, (20580423209/10000000000), (-62500000000000000000/30870634810359008238453), 2⟩, ⟨8, (113/240), (33/70), 0, 0, (20581842603/10000000000), (-1000000000000000000000/144072898188708587149821), 2⟩],
   [⟨8, (79/168), (33/70), (1/2), (991701139/2000000000), (20581842603/10000000000), (850000000000000000000/3601822455440131733489), 3⟩],
   (3303423147072465711/6940796316718750000)⟩

theorem checked1 : input1.check 17 strip395Cell1 strip395Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip395Box0.domain 17)
  | 0 => some ⟨strip395Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip395Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip395Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip395
