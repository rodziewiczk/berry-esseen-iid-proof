module

public import Step16.CountPlacement.Strip273

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip273

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(75/64),
   [0],
   [⟨4, (13/40), (137/420), (1/4), (13109293/40000000), (18752717113/10000000000), (-25437500000/49225882419), 3⟩],
   [⟨4, (13/40), (137/420), (1/2), (1480372401/2500000000), (18752717113/10000000000), (-18875000000/49225882419), 3⟩],
   (-12272456076024245623636821899292051/10469157282849646671875000000000000)⟩

theorem checked0 : input0.check 16 strip273Cell0 strip273Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (13/40), (137/420), (-1/2), (-4881175497/10000000000), (18752717113/10000000000), (-18875000000/49225882419), 3⟩],
   [⟨5, (13/40), (137/420), 0, (274857/125000000), (18752717113/10000000000), (-5750000000/49225882419), 2⟩],
   (-2637394124725069459486/4348726871337545540625)⟩

theorem checked1 : input1.check 16 strip273Cell1 strip273Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip273Box0.domain 16)
  | 0 => some ⟨strip273Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip273Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip273Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip273
