module

public import Step16.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip227

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input22 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), (-1/4), (-1085833357/5000000000), (17787865619/10000000000), (-2593750000/7782191207), 3⟩],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   (-538607994318307508097516867088559737889/828397267645586527212656250000000000000)⟩

theorem checked22 : input22.check 16 strip227Cell22 strip227Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (227/840), (19/70), 0, (138454089/5000000000), (17787865619/10000000000), (-1500000000/7782191207), 2⟩],
   [⟨4, (227/840), (19/70), (1/8), (1527118087/10000000000), (17787865619/10000000000), (-953125000/7782191207), 2⟩],
   (-408708002176524427300987/883623752155292295693500)⟩

theorem checked23 : input23.check 16 strip227Cell23 strip227Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip227Box3.domain 16)
  | 22 => some ⟨strip227Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip227Cell23, input23.certify checked23⟩
  | _ => none

theorem covers3 : strip227Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip227
