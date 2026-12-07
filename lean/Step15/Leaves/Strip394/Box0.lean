module

public import Step15.CountPlacement.Strip394

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip394

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (197/420), (79/168), (-1/2), (-2531034879/5000000000), (1208161283/625000000), (-3875000000000000000000/13531406368249257324907), 2⟩],
   [⟨7, (197/420), (263/560), 0, 0, (151009313/78125000), (-312500000000000000000/13530434443078526678257), 2⟩, ⟨7, (263/560), (79/168), 0, 0, (1208161283/625000000), (-375000000000000000000/13531406368249257324907), 2⟩],
   (-7568841875311065221237780537793759/135401206561530256832617187500000000)⟩

theorem checked0 : input0.check 15 strip394Cell0 strip394Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (197/420), (263/560), 0, 0, (151009313/78125000), (-312500000000000000000/13530434443078526678257), 2⟩, ⟨7, (263/560), (79/168), 0, 0, (1208161283/625000000), (-375000000000000000000/13531406368249257324907), 2⟩],
   [⟨7, (197/420), (79/168), (1/2), (623635641/1250000000), (1208161283/625000000), (976562500000000000000/4228564490926199831673), 3⟩],
   (109267523131531581621/219233715065024000000)⟩

theorem checked1 : input1.check 15 strip394Cell1 strip394Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip394Box0.domain 15)
  | 0 => some ⟨strip394Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip394Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip394Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip394
