module

public import BerryEsseen.Certificates.SignedMesh.From196

/-! # Directed binomial endpoint replay at 229–261 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem strip229 : strip 229 = true := by decide +kernel
private theorem strip230 : strip 230 = true := by decide +kernel
private theorem strip231 : strip 231 = true := by decide +kernel
private theorem strip232 : strip 232 = true := by decide +kernel
private theorem strip233 : strip 233 = true := by decide +kernel
private theorem strip234 : strip 234 = true := by decide +kernel
private theorem strip235 : strip 235 = true := by decide +kernel
private theorem strip236 : strip 236 = true := by decide +kernel
private theorem strip237 : strip 237 = true := by decide +kernel
private theorem strip238 : strip 238 = true := by decide +kernel
private theorem strip239 : strip 239 = true := by decide +kernel
private theorem strip240 : strip 240 = true := by decide +kernel
private theorem strip241 : strip 241 = true := by decide +kernel
private theorem strip242 : strip 242 = true := by decide +kernel
private theorem strip243 : strip 243 = true := by decide +kernel
private theorem strip244 : strip 244 = true := by decide +kernel
private theorem strip245 : strip 245 = true := by decide +kernel
private theorem strip246 : strip 246 = true := by decide +kernel
private theorem strip247 : strip 247 = true := by decide +kernel
private theorem strip248 : strip 248 = true := by decide +kernel
private theorem strip249 : strip 249 = true := by decide +kernel
private theorem strip250 : strip 250 = true := by decide +kernel
private theorem strip251 : strip 251 = true := by decide +kernel
private theorem strip252 : strip 252 = true := by decide +kernel
private theorem strip253 : strip 253 = true := by decide +kernel
private theorem strip254 : strip 254 = true := by decide +kernel
private theorem strip255 : strip 255 = true := by decide +kernel
private theorem strip256 : strip 256 = true := by decide +kernel
private theorem strip257 : strip 257 = true := by decide +kernel
private theorem strip258 : strip 258 = true := by decide +kernel
private theorem strip259 : strip 259 = true := by decide +kernel
private theorem strip260 : strip 260 = true := by decide +kernel
private theorem strip261 : strip 261 = true := by decide +kernel

/-- Both adjacent counts are checked at each eligible rational endpoint. -/
theorem verified_229_to_261 {n : ℕ} (lo : 229 ≤ n) (hi : n ≤ 261) : strip n = true := by
  interval_cases n
  exacts [strip229, strip230, strip231, strip232, strip233, strip234,
    strip235, strip236, strip237, strip238, strip239, strip240,
    strip241, strip242, strip243, strip244, strip245, strip246,
    strip247, strip248, strip249, strip250, strip251, strip252,
    strip253, strip254, strip255, strip256, strip257, strip258,
    strip259, strip260, strip261]

end BerryEsseen.BinaryGrid.SignedMesh
