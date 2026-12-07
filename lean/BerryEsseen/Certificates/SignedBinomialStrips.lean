module

public import BerryEsseen.Certificates.SignedMesh.From295

/-! # Signed central binomial endpoint checks at 196–328 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

/-- Both adjacent counts pass throughout the closed central probability mesh. -/
theorem strips_verified {n : ℕ} (lo : 196 ≤ n) (hi : n ≤ 328) : strip n = true := by
  by_cases a : n ≤ 228
  · exact verified_196_to_228 lo a
  by_cases b : n ≤ 261
  · exact verified_229_to_261 (by omega) b
  by_cases c : n ≤ 294
  · exact verified_262_to_294 (by omega) c
  exact verified_295_to_328 (by omega) hi

end BerryEsseen.BinaryGrid.SignedMesh
