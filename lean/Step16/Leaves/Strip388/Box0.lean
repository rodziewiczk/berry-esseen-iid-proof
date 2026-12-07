module

public import Step16.CountPlacement.Strip388

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip388

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨7, (97/210), (1553/3360), 0, 0, (19942771723/10000000000), (-2075000000/10469955153), 2⟩, ⟨7, (1553/3360), (37/80), 0, 0, (4985917669/2500000000), (-250000000/1246479417), 2⟩, ⟨7, (37/80), (311/672), 0, 0, (9972281241/5000000000), (-1062500000/5235447651), 2⟩, ⟨7, (311/672), (389/840), 0, 0, (9972723571/5000000000), (-4300000000/20942719497), 2⟩],
   [⟨7, (97/210), (389/840), (1/2), (4996807843/10000000000), (9972723571/5000000000), (500000000000000000000/11022483948002755620987), 2⟩],
   (642309500000/3643046484347)⟩

theorem checked0 : input0.check 16 strip388Cell0 strip388Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨8, (97/210), (389/840), (-1/2), (-4825756827/10000000000), (9972723571/5000000000), (500000000000000000000/11022483948002755620987), 2⟩],
   [⟨8, (97/210), (389/840), 0, (16716321/400000000), (9972723571/5000000000), (62000000000000000000000/209427195012052356798753), 3⟩],
   (736042513419824646/1423065032948046875)⟩

theorem checked1 : input1.check 16 strip388Cell1 strip388Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip388Box0.domain 16)
  | 0 => some ⟨strip388Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip388Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip388Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip388
