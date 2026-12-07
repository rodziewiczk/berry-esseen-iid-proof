module

public import BerryEsseen.Certificates.SignedMesh.Coarse

/-! # Directed binomial endpoint replay at 47–96 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem strip47 : coarseStrip 47 = true := by decide +kernel
private theorem strip48 : coarseStrip 48 = true := by decide +kernel
private theorem strip49 : coarseStrip 49 = true := by decide +kernel
private theorem strip50 : coarseStrip 50 = true := by decide +kernel
private theorem strip51 : coarseStrip 51 = true := by decide +kernel
private theorem strip52 : coarseStrip 52 = true := by decide +kernel
private theorem strip53 : coarseStrip 53 = true := by decide +kernel
private theorem strip54 : coarseStrip 54 = true := by decide +kernel
private theorem strip55 : coarseStrip 55 = true := by decide +kernel
private theorem strip56 : coarseStrip 56 = true := by decide +kernel
private theorem strip57 : coarseStrip 57 = true := by decide +kernel
private theorem strip58 : coarseStrip 58 = true := by decide +kernel
private theorem strip59 : coarseStrip 59 = true := by decide +kernel
private theorem strip60 : coarseStrip 60 = true := by decide +kernel
private theorem strip61 : coarseStrip 61 = true := by decide +kernel
private theorem strip62 : coarseStrip 62 = true := by decide +kernel
private theorem strip63 : coarseStrip 63 = true := by decide +kernel
private theorem strip64 : coarseStrip 64 = true := by decide +kernel
private theorem strip65 : coarseStrip 65 = true := by decide +kernel
private theorem strip66 : coarseStrip 66 = true := by decide +kernel
private theorem strip67 : coarseStrip 67 = true := by decide +kernel
private theorem strip68 : coarseStrip 68 = true := by decide +kernel
private theorem strip69 : coarseStrip 69 = true := by decide +kernel
private theorem strip70 : coarseStrip 70 = true := by decide +kernel
private theorem strip71 : coarseStrip 71 = true := by decide +kernel
private theorem strip72 : coarseStrip 72 = true := by decide +kernel
private theorem strip73 : coarseStrip 73 = true := by decide +kernel
private theorem strip74 : coarseStrip 74 = true := by decide +kernel
private theorem strip75 : coarseStrip 75 = true := by decide +kernel
private theorem strip76 : coarseStrip 76 = true := by decide +kernel
private theorem strip77 : coarseStrip 77 = true := by decide +kernel
private theorem strip78 : coarseStrip 78 = true := by decide +kernel
private theorem strip79 : coarseStrip 79 = true := by decide +kernel
private theorem strip80 : coarseStrip 80 = true := by decide +kernel
private theorem strip81 : coarseStrip 81 = true := by decide +kernel
private theorem strip82 : coarseStrip 82 = true := by decide +kernel
private theorem strip83 : coarseStrip 83 = true := by decide +kernel
private theorem strip84 : coarseStrip 84 = true := by decide +kernel
private theorem strip85 : coarseStrip 85 = true := by decide +kernel
private theorem strip86 : coarseStrip 86 = true := by decide +kernel
private theorem strip87 : coarseStrip 87 = true := by decide +kernel
private theorem strip88 : coarseStrip 88 = true := by decide +kernel
private theorem strip89 : coarseStrip 89 = true := by decide +kernel
private theorem strip90 : coarseStrip 90 = true := by decide +kernel
private theorem strip91 : coarseStrip 91 = true := by decide +kernel
private theorem strip92 : coarseStrip 92 = true := by decide +kernel
private theorem strip93 : coarseStrip 93 = true := by decide +kernel
private theorem strip94 : coarseStrip 94 = true := by decide +kernel
private theorem strip95 : coarseStrip 95 = true := by decide +kernel
private theorem strip96 : coarseStrip 96 = true := by decide +kernel

/-- Both counts pass on the closed central mesh at these sample sizes. -/
theorem verified_47_to_96 {n : ℕ} (lo : 47 ≤ n) (hi : n ≤ 96) : coarseStrip n = true := by
  interval_cases n
  exacts [strip47, strip48, strip49, strip50, strip51, strip52,
    strip53, strip54, strip55, strip56, strip57, strip58,
    strip59, strip60, strip61, strip62, strip63, strip64,
    strip65, strip66, strip67, strip68, strip69, strip70,
    strip71, strip72, strip73, strip74, strip75, strip76,
    strip77, strip78, strip79, strip80, strip81, strip82,
    strip83, strip84, strip85, strip86, strip87, strip88,
    strip89, strip90, strip91, strip92, strip93, strip94,
    strip95, strip96]

end BerryEsseen.BinaryGrid.SignedMesh
