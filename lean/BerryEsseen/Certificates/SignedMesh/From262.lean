module

public import BerryEsseen.Certificates.SignedMesh.From229

/-! # Directed binomial endpoint replay at 262–294 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem strip262 : strip 262 = true := by decide +kernel
private theorem strip263 : strip 263 = true := by decide +kernel
private theorem strip264 : strip 264 = true := by decide +kernel
private theorem strip265 : strip 265 = true := by decide +kernel
private theorem strip266 : strip 266 = true := by decide +kernel
private theorem strip267 : strip 267 = true := by decide +kernel
private theorem strip268 : strip 268 = true := by decide +kernel
private theorem strip269 : strip 269 = true := by decide +kernel
private theorem strip270 : strip 270 = true := by decide +kernel
private theorem strip271 : strip 271 = true := by decide +kernel
private theorem strip272 : strip 272 = true := by decide +kernel
private theorem strip273 : strip 273 = true := by decide +kernel
private theorem strip274 : strip 274 = true := by decide +kernel
private theorem strip275 : strip 275 = true := by decide +kernel
private theorem strip276 : strip 276 = true := by decide +kernel
private theorem strip277 : strip 277 = true := by decide +kernel
private theorem strip278 : strip 278 = true := by decide +kernel
private theorem strip279 : strip 279 = true := by decide +kernel
private theorem strip280 : strip 280 = true := by decide +kernel
private theorem strip281 : strip 281 = true := by decide +kernel
private theorem strip282 : strip 282 = true := by decide +kernel
private theorem strip283 : strip 283 = true := by decide +kernel
private theorem strip284 : strip 284 = true := by decide +kernel
private theorem strip285 : strip 285 = true := by decide +kernel
private theorem strip286 : strip 286 = true := by decide +kernel
private theorem strip287 : strip 287 = true := by decide +kernel
private theorem strip288 : strip 288 = true := by decide +kernel
private theorem strip289 : strip 289 = true := by decide +kernel
private theorem strip290 : strip 290 = true := by decide +kernel
private theorem strip291 : strip 291 = true := by decide +kernel
private theorem strip292 : strip 292 = true := by decide +kernel
private theorem strip293 : strip 293 = true := by decide +kernel
private theorem strip294 : strip 294 = true := by decide +kernel

/-- Both adjacent counts are checked at each eligible rational endpoint. -/
theorem verified_262_to_294 {n : ℕ} (lo : 262 ≤ n) (hi : n ≤ 294) : strip n = true := by
  interval_cases n
  exacts [strip262, strip263, strip264, strip265, strip266, strip267,
    strip268, strip269, strip270, strip271, strip272, strip273,
    strip274, strip275, strip276, strip277, strip278, strip279,
    strip280, strip281, strip282, strip283, strip284, strip285,
    strip286, strip287, strip288, strip289, strip290, strip291,
    strip292, strip293, strip294]

end BerryEsseen.BinaryGrid.SignedMesh
