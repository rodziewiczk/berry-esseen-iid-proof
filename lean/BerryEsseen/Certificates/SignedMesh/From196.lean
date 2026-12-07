module

public import BerryEsseen.Certificates.SignedBinomialMesh

/-! # Directed binomial endpoint replay at 196–228 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem strip196 : strip 196 = true := by decide +kernel
private theorem strip197 : strip 197 = true := by decide +kernel
private theorem strip198 : strip 198 = true := by decide +kernel
private theorem strip199 : strip 199 = true := by decide +kernel
private theorem strip200 : strip 200 = true := by decide +kernel
private theorem strip201 : strip 201 = true := by decide +kernel
private theorem strip202 : strip 202 = true := by decide +kernel
private theorem strip203 : strip 203 = true := by decide +kernel
private theorem strip204 : strip 204 = true := by decide +kernel
private theorem strip205 : strip 205 = true := by decide +kernel
private theorem strip206 : strip 206 = true := by decide +kernel
private theorem strip207 : strip 207 = true := by decide +kernel
private theorem strip208 : strip 208 = true := by decide +kernel
private theorem strip209 : strip 209 = true := by decide +kernel
private theorem strip210 : strip 210 = true := by decide +kernel
private theorem strip211 : strip 211 = true := by decide +kernel
private theorem strip212 : strip 212 = true := by decide +kernel
private theorem strip213 : strip 213 = true := by decide +kernel
private theorem strip214 : strip 214 = true := by decide +kernel
private theorem strip215 : strip 215 = true := by decide +kernel
private theorem strip216 : strip 216 = true := by decide +kernel
private theorem strip217 : strip 217 = true := by decide +kernel
private theorem strip218 : strip 218 = true := by decide +kernel
private theorem strip219 : strip 219 = true := by decide +kernel
private theorem strip220 : strip 220 = true := by decide +kernel
private theorem strip221 : strip 221 = true := by decide +kernel
private theorem strip222 : strip 222 = true := by decide +kernel
private theorem strip223 : strip 223 = true := by decide +kernel
private theorem strip224 : strip 224 = true := by decide +kernel
private theorem strip225 : strip 225 = true := by decide +kernel
private theorem strip226 : strip 226 = true := by decide +kernel
private theorem strip227 : strip 227 = true := by decide +kernel
private theorem strip228 : strip 228 = true := by decide +kernel

/-- Both adjacent counts are checked at each eligible rational endpoint. -/
theorem verified_196_to_228 {n : ℕ} (lo : 196 ≤ n) (hi : n ≤ 228) : strip n = true := by
  interval_cases n
  exacts [strip196, strip197, strip198, strip199, strip200, strip201,
    strip202, strip203, strip204, strip205, strip206, strip207,
    strip208, strip209, strip210, strip211, strip212, strip213,
    strip214, strip215, strip216, strip217, strip218, strip219,
    strip220, strip221, strip222, strip223, strip224, strip225,
    strip226, strip227, strip228]

end BerryEsseen.BinaryGrid.SignedMesh
