module

public import BerryEsseen.Certificates.SignedMesh.From47

/-! # Directed binomial endpoint replay at 97–146 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem strip97 : coarseStrip 97 = true := by decide +kernel
private theorem strip98 : coarseStrip 98 = true := by decide +kernel
private theorem strip99 : coarseStrip 99 = true := by decide +kernel
private theorem strip100 : coarseStrip 100 = true := by decide +kernel
private theorem strip101 : coarseStrip 101 = true := by decide +kernel
private theorem strip102 : coarseStrip 102 = true := by decide +kernel
private theorem strip103 : coarseStrip 103 = true := by decide +kernel
private theorem strip104 : coarseStrip 104 = true := by decide +kernel
private theorem strip105 : coarseStrip 105 = true := by decide +kernel
private theorem strip106 : coarseStrip 106 = true := by decide +kernel
private theorem strip107 : coarseStrip 107 = true := by decide +kernel
private theorem strip108 : coarseStrip 108 = true := by decide +kernel
private theorem strip109 : coarseStrip 109 = true := by decide +kernel
private theorem strip110 : coarseStrip 110 = true := by decide +kernel
private theorem strip111 : coarseStrip 111 = true := by decide +kernel
private theorem strip112 : coarseStrip 112 = true := by decide +kernel
private theorem strip113 : coarseStrip 113 = true := by decide +kernel
private theorem strip114 : coarseStrip 114 = true := by decide +kernel
private theorem strip115 : coarseStrip 115 = true := by decide +kernel
private theorem strip116 : coarseStrip 116 = true := by decide +kernel
private theorem strip117 : coarseStrip 117 = true := by decide +kernel
private theorem strip118 : coarseStrip 118 = true := by decide +kernel
private theorem strip119 : coarseStrip 119 = true := by decide +kernel
private theorem strip120 : coarseStrip 120 = true := by decide +kernel
private theorem strip121 : coarseStrip 121 = true := by decide +kernel
private theorem strip122 : coarseStrip 122 = true := by decide +kernel
private theorem strip123 : coarseStrip 123 = true := by decide +kernel
private theorem strip124 : coarseStrip 124 = true := by decide +kernel
private theorem strip125 : coarseStrip 125 = true := by decide +kernel
private theorem strip126 : coarseStrip 126 = true := by decide +kernel
private theorem strip127 : coarseStrip 127 = true := by decide +kernel
private theorem strip128 : coarseStrip 128 = true := by decide +kernel
private theorem strip129 : coarseStrip 129 = true := by decide +kernel
private theorem strip130 : coarseStrip 130 = true := by decide +kernel
private theorem strip131 : coarseStrip 131 = true := by decide +kernel
private theorem strip132 : coarseStrip 132 = true := by decide +kernel
private theorem strip133 : coarseStrip 133 = true := by decide +kernel
private theorem strip134 : coarseStrip 134 = true := by decide +kernel
private theorem strip135 : coarseStrip 135 = true := by decide +kernel
private theorem strip136 : coarseStrip 136 = true := by decide +kernel
private theorem strip137 : coarseStrip 137 = true := by decide +kernel
private theorem strip138 : coarseStrip 138 = true := by decide +kernel
private theorem strip139 : coarseStrip 139 = true := by decide +kernel
private theorem strip140 : coarseStrip 140 = true := by decide +kernel
private theorem strip141 : coarseStrip 141 = true := by decide +kernel
private theorem strip142 : coarseStrip 142 = true := by decide +kernel
private theorem strip143 : coarseStrip 143 = true := by decide +kernel
private theorem strip144 : coarseStrip 144 = true := by decide +kernel
private theorem strip145 : coarseStrip 145 = true := by decide +kernel
private theorem strip146 : coarseStrip 146 = true := by decide +kernel

/-- Both counts pass on the closed central mesh at these sample sizes. -/
theorem verified_97_to_146 {n : ℕ} (lo : 97 ≤ n) (hi : n ≤ 146) : coarseStrip n = true := by
  interval_cases n
  exacts [strip97, strip98, strip99, strip100, strip101, strip102,
    strip103, strip104, strip105, strip106, strip107, strip108,
    strip109, strip110, strip111, strip112, strip113, strip114,
    strip115, strip116, strip117, strip118, strip119, strip120,
    strip121, strip122, strip123, strip124, strip125, strip126,
    strip127, strip128, strip129, strip130, strip131, strip132,
    strip133, strip134, strip135, strip136, strip137, strip138,
    strip139, strip140, strip141, strip142, strip143, strip144,
    strip145, strip146]

end BerryEsseen.BinaryGrid.SignedMesh
