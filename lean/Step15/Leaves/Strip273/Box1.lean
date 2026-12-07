module

public import Step15.CountPlacement.Strip273

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip273

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (13/40), (137/420), (-1/2), (-4871913759/10000000000), (4539310067/2500000000), (-13750000000000000000000/63550340937043650544911), 2⟩],
   [⟨5, (13/40), (137/420), (-3/8), (-1804331999/5000000000), (4539310067/2500000000), (-3125000000000000000000/21183446979014550181637), 2⟩],
   (-2049360795235113780729975074994431/4757122987599736710937500000000000)⟩

theorem checked15 : input15.check 15 strip273Cell15 strip273Box1.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (13/40), (137/420), (-3/8), (-1804331999/5000000000), (4539310067/2500000000), (-3125000000000000000000/21183446979014550181637), 2⟩],
   [⟨5, (13/40), (137/420), (-5/16), (-2971836237/10000000000), (4539310067/2500000000), (-7187500000000000000000/63550340937043650544911), 2⟩],
   (-66275076269531250/202970580804255433)⟩

theorem checked16 : input16.check 15 strip273Cell16 strip273Box1.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (13/40), (137/420), (-5/16), (-2971836237/10000000000), (4539310067/2500000000), (-7187500000000000000000/63550340937043650544911), 2⟩],
   [⟨5, (13/40), (137/420), (-1/4), (-233252469/1000000000), (4539310067/2500000000), (-5000000000000000000000/63550340937043650544911), 2⟩],
   (-133152393505859375/608911742412766299)⟩

theorem checked17 : input17.check 15 strip273Cell17 strip273Box1.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (13/40), (137/420), (-1/4), (-233252469/1000000000), (4539310067/2500000000), (-5000000000000000000000/63550340937043650544911), 2⟩],
   [⟨5, (13/40), (137/420), 0, (7322853/312500000), (4539310067/2500000000), (78125000000000000000/1323965436471156268419), 2⟩],
   (199475000000/821997861399)⟩

theorem checked18 : input18.check 15 strip273Cell18 strip273Box1.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (13/40), (137/420), 0, (7322853/312500000), (4539310067/2500000000), (78125000000000000000/1323965436471156268419), 2⟩],
   [⟨5, (13/40), (137/420), (1/8), (756129897/5000000000), (4539310067/2500000000), (507812500000000000000/3971896309413468805257), 2⟩],
   (1545611398886252327/4109989306995000000)⟩

theorem checked19 : input19.check 15 strip273Cell19 strip273Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip273Box1.domain 15)
  | 15 => some ⟨strip273Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip273Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip273Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip273Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip273Cell19, input19.certify checked19⟩
  | _ => none

theorem covers1 : strip273Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip273
