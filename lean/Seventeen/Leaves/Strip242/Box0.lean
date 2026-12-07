module

public import Seventeen.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip242

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (121/420), (81/280), (1/8), (857539637/5000000000), (18695430797/10000000000), (-55500000000000000000000/130868015559529000596767), 3⟩],
   [⟨4, (121/420), (81/280), (3/16), (72989231/312500000), (18695430797/10000000000), (-51125000000000000000000/130868015559529000596767), 3⟩],
   (-35931711228389699414140359453398441537/27678248826892270895234375000000000000)⟩

theorem checked0 : input0.check 17 strip242Cell0 strip242Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (121/420), (81/280), (-13/16), (-7780162231/10000000000), (18695430797/10000000000), (-51125000000000000000000/130868015559529000596767), 3⟩],
   [⟨5, (121/420), (81/280), (-3/4), (-897825729/1250000000), (18695430797/10000000000), (-4250000000000000000000/11897092323593545508797), 3⟩],
   (-422979223460500000000/354281584984221067459)⟩

theorem checked1 : input1.check 17 strip242Cell1 strip242Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (121/420), (81/280), (-3/4), (-897825729/1250000000), (18695430797/10000000000), (-4250000000000000000000/11897092323593545508797), 3⟩],
   [⟨5, (121/420), (81/280), (-1/2), (-4726673889/10000000000), (18695430797/10000000000), (-29250000000000000000000/130868015559529000596767), 2⟩],
   (-2175379094875000000/2927946983340669979)⟩

theorem checked2 : input2.check 17 strip242Cell2 strip242Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (121/420), (81/280), (-1/2), (-4726673889/10000000000), (18695430797/10000000000), (-29250000000000000000000/130868015559529000596767), 2⟩],
   [⟨5, (121/420), (81/280), 0, (364308701/10000000000), (18695430797/10000000000), (1437500000000000000000/32717003897105620033011), 2⟩],
   (-15603849279973312190885157/23164565172045223641550000)⟩

theorem checked3 : input3.check 17 strip242Cell3 strip242Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip242Box0.domain 17)
  | 0 => some ⟨strip242Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip242Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip242Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip242Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip242Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip242
