module

public import BerryEsseen.Certificates.Stationary625Cover
import all BerryEsseen.Certificates.Stationary625Cover
import all BerryEsseen.Certificates.StationaryLowCover

/-! # Signed panel certificates for 421–529 summands

The 61 boxes use the same integration rule as the cover for 529–700.
The reciprocal square root now lies between 1/23 and 100/2051. -/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

private def lowerCol405 : Column := ⟨405,20371,20430,678,[445]⟩
private def lowerCol409 : Column := ⟨409,20339,20372,391,[445]⟩
private def lowerCol412 : Column := ⟨412,20317,20340,245,[336,445]⟩
private def lowerCol414 : Column := ⟨414,20302,20318,174,[293,362,445]⟩
private def lowerCol416 : Column := ⟨416,20288,20303,127,[254,273,295,321,352,389,433,445]⟩
private def lowerCol417 : Column := ⟨417,20281,20289,118,[266,298,336,380,433,445]⟩
private def lowerCol418 : Column := ⟨418,20274,20282,110,[260,285,314,348,387,434,445]⟩
private def lowerCol419 : Column := ⟨419,20267,20275,108,[259,283,311,343,381,426,445]⟩
private def lowerCol420 : Column := ⟨420,20261,20268,108,[261,287,317,352,393,442,445]⟩
private def lowerCol422 : Column := ⟨422,20247,20262,112,[250,263,278,296,317,341,369,402,441,445]⟩
private def lowerCol424 : Column := ⟨424,20235,20248,132,[273,314,364,426,445]⟩
private def lowerCol428 : Column := ⟨428,20210,20236,182,[295,370,445]⟩
private def lowerCol436 : Column := ⟨436,20165,20211,349,[445]⟩

private def lowerColumns := [lowerCol405,lowerCol409,lowerCol412,lowerCol414,lowerCol416,lowerCol417,lowerCol418,lowerCol419,lowerCol420,lowerCol422,lowerCol424,lowerCol428,lowerCol436]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkedlower405 : shortColumnCheck .lower 398 lowerCol405 = true := by decide +kernel
private theorem checkedlower409 : shortColumnCheck .lower 405 lowerCol409 = true := by decide +kernel
private theorem checkedlower412 : shortColumnCheck .lower 409 lowerCol412 = true := by decide +kernel
private theorem checkedlower414 : shortColumnCheck .lower 412 lowerCol414 = true := by decide +kernel
private theorem checkedlower416 : shortColumnCheck .lower 414 lowerCol416 = true := by decide +kernel
private theorem checkedlower417 : shortColumnCheck .lower 416 lowerCol417 = true := by decide +kernel
private theorem checkedlower418 : shortColumnCheck .lower 417 lowerCol418 = true := by decide +kernel
private theorem checkedlower419 : shortColumnCheck .lower 418 lowerCol419 = true := by decide +kernel
private theorem checkedlower420 : shortColumnCheck .lower 419 lowerCol420 = true := by decide +kernel
private theorem checkedlower422 : shortColumnCheck .lower 420 lowerCol422 = true := by decide +kernel
private theorem checkedlower424 : shortColumnCheck .lower 422 lowerCol424 = true := by decide +kernel
private theorem checkedlower428 : shortColumnCheck .lower 424 lowerCol428 = true := by decide +kernel
private theorem checkedlower436 : shortColumnCheck .lower 428 lowerCol436 = true := by decide +kernel

private theorem lowerGrid : gridCheck Column.right (shortColumnCheck .lower) 436 398 lowerColumns = true := by
  apply nextShortColumn checkedlower405 (by decide)
  apply nextShortColumn checkedlower409 (by decide)
  apply nextShortColumn checkedlower412 (by decide)
  apply nextShortColumn checkedlower414 (by decide)
  apply nextShortColumn checkedlower416 (by decide)
  apply nextShortColumn checkedlower417 (by decide)
  apply nextShortColumn checkedlower418 (by decide)
  apply nextShortColumn checkedlower419 (by decide)
  apply nextShortColumn checkedlower420 (by decide)
  apply nextShortColumn checkedlower422 (by decide)
  apply nextShortColumn checkedlower424 (by decide)
  apply nextShortColumn checkedlower428 (by decide)
  apply nextShortColumn checkedlower436 (by decide)
  rfl

/-- Every point of the continuous probability/count rectangle has a checked box. -/
theorem cell_cover_421 {p d : ℝ} (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    ∃ (B : LowBox) (cap : ℕ), B.AcceptsShort .lower cap ∧
      p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000) ∧
      -d ∈ Icc ((B.dLo:ℝ)/1000) ((B.dHi:ℝ)/1000) :=
  shortGrid_covers .lower lowerColumns lowerGrid hp hd

end BerryEsseen.StationaryPanels
