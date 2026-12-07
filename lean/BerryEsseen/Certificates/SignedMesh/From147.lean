module

public import BerryEsseen.Certificates.SignedMesh.From97

/-! # Directed binomial endpoint replay at 147–195 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem strip147 : coarseStrip 147 = true := by decide +kernel
private theorem strip148 : coarseStrip 148 = true := by decide +kernel
private theorem strip149 : coarseStrip 149 = true := by decide +kernel
private theorem strip150 : coarseStrip 150 = true := by decide +kernel
private theorem strip151 : coarseStrip 151 = true := by decide +kernel
private theorem strip152 : coarseStrip 152 = true := by decide +kernel
private theorem strip153 : coarseStrip 153 = true := by decide +kernel
private theorem strip154 : coarseStrip 154 = true := by decide +kernel
private theorem strip155 : coarseStrip 155 = true := by decide +kernel
private theorem strip156 : coarseStrip 156 = true := by decide +kernel
private theorem strip157 : coarseStrip 157 = true := by decide +kernel
private theorem strip158 : coarseStrip 158 = true := by decide +kernel
private theorem strip159 : coarseStrip 159 = true := by decide +kernel
private theorem strip160 : coarseStrip 160 = true := by decide +kernel
private theorem strip161 : coarseStrip 161 = true := by decide +kernel
private theorem strip162 : coarseStrip 162 = true := by decide +kernel
private theorem strip163 : coarseStrip 163 = true := by decide +kernel
private theorem strip164 : coarseStrip 164 = true := by decide +kernel
private theorem strip165 : coarseStrip 165 = true := by decide +kernel
private theorem strip166 : coarseStrip 166 = true := by decide +kernel
private theorem strip167 : coarseStrip 167 = true := by decide +kernel
private theorem strip168 : coarseStrip 168 = true := by decide +kernel
private theorem strip169 : coarseStrip 169 = true := by decide +kernel
private theorem strip170 : coarseStrip 170 = true := by decide +kernel
private theorem strip171 : coarseStrip 171 = true := by decide +kernel
private theorem strip172 : coarseStrip 172 = true := by decide +kernel
private theorem strip173 : coarseStrip 173 = true := by decide +kernel
private theorem strip174 : coarseStrip 174 = true := by decide +kernel
private theorem strip175 : coarseStrip 175 = true := by decide +kernel
private theorem strip176 : coarseStrip 176 = true := by decide +kernel
private theorem strip177 : coarseStrip 177 = true := by decide +kernel
private theorem strip178 : coarseStrip 178 = true := by decide +kernel
private theorem strip179 : coarseStrip 179 = true := by decide +kernel
private theorem strip180 : coarseStrip 180 = true := by decide +kernel
private theorem strip181 : coarseStrip 181 = true := by decide +kernel
private theorem strip182 : coarseStrip 182 = true := by decide +kernel
private theorem strip183 : coarseStrip 183 = true := by decide +kernel
private theorem strip184 : coarseStrip 184 = true := by decide +kernel
private theorem strip185 : coarseStrip 185 = true := by decide +kernel
private theorem strip186 : coarseStrip 186 = true := by decide +kernel
private theorem strip187 : coarseStrip 187 = true := by decide +kernel
private theorem strip188 : coarseStrip 188 = true := by decide +kernel
private theorem strip189 : coarseStrip 189 = true := by decide +kernel
private theorem strip190 : coarseStrip 190 = true := by decide +kernel
private theorem strip191 : coarseStrip 191 = true := by decide +kernel
private theorem strip192 : coarseStrip 192 = true := by decide +kernel
private theorem strip193 : coarseStrip 193 = true := by decide +kernel
private theorem strip194 : coarseStrip 194 = true := by decide +kernel
private theorem strip195 : coarseStrip 195 = true := by decide +kernel

/-- Both counts pass on the closed central mesh at these sample sizes. -/
theorem verified_147_to_195 {n : ℕ} (lo : 147 ≤ n) (hi : n ≤ 195) : coarseStrip n = true := by
  interval_cases n
  exacts [strip147, strip148, strip149, strip150, strip151, strip152,
    strip153, strip154, strip155, strip156, strip157, strip158,
    strip159, strip160, strip161, strip162, strip163, strip164,
    strip165, strip166, strip167, strip168, strip169, strip170,
    strip171, strip172, strip173, strip174, strip175, strip176,
    strip177, strip178, strip179, strip180, strip181, strip182,
    strip183, strip184, strip185, strip186, strip187, strip188,
    strip189, strip190, strip191, strip192, strip193, strip194,
    strip195]

end BerryEsseen.BinaryGrid.SignedMesh
