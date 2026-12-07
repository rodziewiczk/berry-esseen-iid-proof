module

public import BerryEsseen.Certificates.SignedMesh.From262

/-! # Directed binomial endpoint replay at 295–328 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem strip295 : strip 295 = true := by decide +kernel
private theorem strip296 : strip 296 = true := by decide +kernel
private theorem strip297 : strip 297 = true := by decide +kernel
private theorem strip298 : strip 298 = true := by decide +kernel
private theorem strip299 : strip 299 = true := by decide +kernel
private theorem strip300 : strip 300 = true := by decide +kernel
private theorem strip301 : strip 301 = true := by decide +kernel
private theorem strip302 : strip 302 = true := by decide +kernel
private theorem strip303 : strip 303 = true := by decide +kernel
private theorem strip304 : strip 304 = true := by decide +kernel
private theorem strip305 : strip 305 = true := by decide +kernel
private theorem strip306 : strip 306 = true := by decide +kernel
private theorem strip307 : strip 307 = true := by decide +kernel
private theorem strip308 : strip 308 = true := by decide +kernel
private theorem strip309 : strip 309 = true := by decide +kernel
private theorem strip310 : strip 310 = true := by decide +kernel
private theorem strip311 : strip 311 = true := by decide +kernel
private theorem strip312 : strip 312 = true := by decide +kernel
private theorem strip313 : strip 313 = true := by decide +kernel
private theorem strip314 : strip 314 = true := by decide +kernel
private theorem strip315 : strip 315 = true := by decide +kernel
private theorem strip316 : strip 316 = true := by decide +kernel
private theorem strip317 : strip 317 = true := by decide +kernel
private theorem strip318 : strip 318 = true := by decide +kernel
private theorem strip319 : strip 319 = true := by decide +kernel
private theorem strip320 : strip 320 = true := by decide +kernel
private theorem strip321 : strip 321 = true := by decide +kernel
private theorem strip322 : strip 322 = true := by decide +kernel
private theorem strip323 : strip 323 = true := by decide +kernel
private theorem strip324 : strip 324 = true := by decide +kernel
private theorem strip325 : strip 325 = true := by decide +kernel
private theorem strip326 : strip 326 = true := by decide +kernel
private theorem strip327 : strip 327 = true := by decide +kernel
private theorem strip328 : strip 328 = true := by decide +kernel

/-- Both adjacent counts are checked at each eligible rational endpoint. -/
theorem verified_295_to_328 {n : ℕ} (lo : 295 ≤ n) (hi : n ≤ 328) : strip n = true := by
  interval_cases n
  exacts [strip295, strip296, strip297, strip298, strip299, strip300,
    strip301, strip302, strip303, strip304, strip305, strip306,
    strip307, strip308, strip309, strip310, strip311, strip312,
    strip313, strip314, strip315, strip316, strip317, strip318,
    strip319, strip320, strip321, strip322, strip323, strip324,
    strip325, strip326, strip327, strip328]

end BerryEsseen.BinaryGrid.SignedMesh
