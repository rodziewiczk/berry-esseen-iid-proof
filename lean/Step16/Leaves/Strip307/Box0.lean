module

public import Step16.CountPlacement.Strip307

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip307

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [(-3/8), (4307/4096)],
   [⟨5, (307/840), (11/30), 0, (61952321/5000000000), (9637888197/5000000000), (-3250000000/7228416147), 3⟩],
   [⟨5, (307/840), (11/30), (1/4), (2635363881/10000000000), (9637888197/5000000000), (-2312500000/7228416147), 2⟩],
   (-7070292709699689832306319064254249901/7595769377155522731136718750000000000)⟩

theorem checked0 : input0.check 16 strip307Cell0 strip307Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨5, (307/840), (11/30), (1/4), (2635363881/10000000000), (9637888197/5000000000), (-2312500000/7228416147), 2⟩],
   [⟨5, (307/840), (11/30), (1/2), (5253069071/10000000000), (9637888197/5000000000), (-1375000000/7228416147), 2⟩],
   (-1085079989806200000000/1944516960551813819171)⟩

theorem checked1 : input1.check 16 strip307Cell1 strip307Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (307/840), (11/30), (-1/2), (-1005074629/2000000000), (9637888197/5000000000), (-1375000000/7228416147), 2⟩],
   [⟨6, (307/840), (11/30), 0, (4758299/625000000), (9637888197/5000000000), (4000000000000000000000/57827329188014456832297), 2⟩],
   (107237760000000/393993534453259)⟩

theorem checked2 : input2.check 16 strip307Cell2 strip307Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (307/840), (11/30), 0, (4758299/625000000), (9637888197/5000000000), (4000000000000000000000/57827329188014456832297), 2⟩],
   [⟨6, (307/840), (11/30), (1/4), (1306106553/5000000000), (9637888197/5000000000), (11500000000000000000000/57827329188014456832297), 3⟩],
   (64808350690783937139/196996767226629500000)⟩

theorem checked3 : input3.check 16 strip307Cell3 strip307Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip307Box0.domain 16)
  | 0 => some ⟨strip307Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip307Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip307Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip307Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip307Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip307
