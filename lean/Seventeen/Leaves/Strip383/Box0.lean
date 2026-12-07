module

public import Seventeen.CountPlacement.Strip383

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip383

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨7, (383/840), (767/1680), 0, 0, (20537531839/10000000000), (-159875000000000000000000/431288168595080662123797), 2⟩, ⟨7, (767/1680), (16/35), 0, 0, (20539658007/10000000000), (-6750000000000000000000/17972200753379295022831), 2⟩],
   [⟨7, (383/840), (16/35), (1/2), (322728799/625000000), (20539658007/10000000000), (-125000000000000000000/945905302809436580149), 2⟩],
   (-78142278990393804841057761869661629/198303224045293939660644531250000000)⟩

theorem checked0 : input0.check 17 strip383Cell0 strip383Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (383/840), (16/35), (-1/2), (-1014185701/2000000000), (20539658007/10000000000), (-125000000000000000000/945905302809436580149), 2⟩],
   [⟨8, (383/840), (16/35), 0, (9457293/2500000000), (20539658007/10000000000), (8000000000000000000000/71888803027965485376759), 2⟩],
   (175099155000000/435876223359371)⟩

theorem checked1 : input1.check 17 strip383Cell1 strip383Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (383/840), (16/35), 0, (9457293/2500000000), (20539658007/10000000000), (8000000000000000000000/71888803027965485376759), 2⟩],
   [⟨8, (383/840), (16/35), (1/2), (1251265853/2500000000), (20539658007/10000000000), (8500000000000000000000/23962934342655161792253), 3⟩],
   (36224296596628413273/68105659899901718750)⟩

theorem checked2 : input2.check 17 strip383Cell2 strip383Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip383Box0.domain 17)
  | 0 => some ⟨strip383Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip383Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip383Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip383Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip383
