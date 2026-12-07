module

public import BerryEsseen.Certificates.PrawitzCellData

/-! Common conversion used by the panel and count checkers. -/

@[expose] public section
namespace BerryEsseen.FiniteAcq

@[inline] def uratToRat (u : URat) : ℚ := (u.num : ℚ) / (u.den : ℚ)

end BerryEsseen.FiniteAcq
