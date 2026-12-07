module

public import Step16.CountPlacement.Strip352

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip352

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (44/105), (47/112), 0, 0, (19740019437/10000000000), (-12500000000/34545034013), 2⟩, ⟨6, (47/112), (353/840), 0, 0, (19743881627/10000000000), (-19000000000/51827689263), 2⟩],
   [⟨6, (44/105), (353/840), (1/2), (1274751733/2500000000), (19743881627/10000000000), (-5875000000/51827689263), 2⟩],
   (-39069736506655670689277023994030199711/122233829570116607552000000000000000000)⟩

theorem checked0 : input0.check 16 strip352Cell0 strip352Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (44/105), (353/840), (-1/2), (-2525822773/5000000000), (19743881627/10000000000), (-5875000000/51827689263), 2⟩],
   [⟨7, (44/105), (353/840), 0, (97134233/10000000000), (19743881627/10000000000), (58000000000000000000000/414621514188103655378547), 2⟩],
   (1623227812500/3310735432411)⟩

theorem checked1 : input1.check 16 strip352Cell1 strip352Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (44/105), (353/840), 0, (97134233/10000000000), (19743881627/10000000000), (58000000000000000000000/414621514188103655378547), 2⟩],
   [⟨7, (44/105), (353/840), (1/2), (5060842517/10000000000), (19743881627/10000000000), (163000000000000000000000/414621514188103655378547), 3⟩],
   (59164005965970961503/84754827069721600000)⟩

theorem checked2 : input2.check 16 strip352Cell2 strip352Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip352Box0.domain 16)
  | 0 => some ⟨strip352Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip352Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip352Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip352Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip352
