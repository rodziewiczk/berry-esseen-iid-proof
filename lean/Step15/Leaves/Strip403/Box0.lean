module

public import Step15.CountPlacement.Strip403

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip403

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (403/840), (101/210), (-1/2), (-627540079/1250000000), (19350859989/10000000000), (-12500000000000000000000/33864004975239032738809), 3⟩],
   [⟨7, (403/840), (269/560), 0, 0, (19349967371/10000000000), (-14375000000000000000000/135449771574320878393859), 2⟩, ⟨7, (269/560), (101/210), 0, 0, (19350859989/10000000000), (-3750000000000000000000/33864004975239032738809), 2⟩],
   (-78193622477683813904266804014028950441/253190646610367363958125000000000000000)⟩

theorem checked0 : input0.check 15 strip403Cell0 strip403Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (403/840), (269/560), 0, 0, (19349967371/10000000000), (-14375000000000000000000/135449771574320878393859), 2⟩, ⟨7, (269/560), (101/210), 0, 0, (19350859989/10000000000), (-3750000000000000000000/33864004975239032738809), 2⟩],
   [⟨7, (403/840), (101/210), (1/2), (2509002337/5000000000), (19350859989/10000000000), (125000000000000000000/846600124550637431079), 2⟩],
   (124825153783963599981/274947933748523750000)⟩

theorem checked1 : input1.check 15 strip403Cell1 strip403Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip403Box0.domain 15)
  | 0 => some ⟨strip403Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip403Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip403Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip403
