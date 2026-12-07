module

public import BerryEsseen.Certificates.SignedMesh.From147

/-! # Signed central binomial endpoint checks at 47–195 summands -/

@[expose] public section
namespace BerryEsseen.BinaryGrid.SignedMesh

/-- All lower-range signed endpoints pass at their analytic mesh spacing. -/
theorem lower_strips_verified {n : ℕ} (lo : 47 ≤ n) (hi : n ≤ 195) : coarseStrip n = true := by
  by_cases a : n ≤ 96
  · exact verified_47_to_96 lo a
  by_cases b : n ≤ 146
  · exact verified_97_to_146 (by omega) b
  exact verified_147_to_195 (by omega) hi

end BerryEsseen.BinaryGrid.SignedMesh
