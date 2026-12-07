module

public import BerryEsseen.Certificates.Stationary625Panels
import all BerryEsseen.Certificates.StationaryLowCover

/-! # Checked stationary integral cells at sample sizes 529–700

There are 37 boxes, each with 876 signed integration panels. The
two grid checks also establish continuous coverage of both coordinates. -/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

def LowBox.Accepts625 (B : LowBox) (cap : ℕ) : Prop :=
  398 ≤ B.pLo ∧ B.pHi ≤ 436 ∧ B.SigmaValid ∧ B.Margin625 cap ∧ cap ≤ 2000 ∧
    100*midTotal B 876 ≤ (cap:ℤ)*96*prawitzGridScale

instance (B : LowBox) (cap : ℕ) : Decidable (B.Accepts625 cap) := by
  unfold LowBox.Accepts625
  infer_instance

def LowBox.AcceptsShort (B : LowBox) (w : ShortBand) (cap : ℕ) : Prop :=
  398 ≤ B.pLo ∧ B.pHi ≤ 436 ∧ B.SigmaValid ∧ B.ShortMargin w cap ∧ cap ≤ 2000 ∧
    100*shortTotal w B 876 ≤ (cap:ℤ)*96*prawitzGridScale

instance (B : LowBox) (w : ShortBand) (cap : ℕ) : Decidable (B.AcceptsShort w cap) := by
  unfold LowBox.AcceptsShort
  infer_instance

private def shortColumnCheck (w : ShortBand) (left : ℕ) (c : Column) :=
  gridCheck id (fun l h => decide ((c.box left l h).AcceptsShort w c.cap)) 445 238 c.ends

private theorem nextShortColumn {w : ShortBand} {left : ℕ} {c : Column} {cs : List Column}
    (hc : shortColumnCheck w left c = true) (ho : left < c.right)
    (tail : gridCheck Column.right (shortColumnCheck w) 436 c.right cs = true) :
    gridCheck Column.right (shortColumnCheck w) 436 left (c::cs) = true := by
  simp only [gridCheck,decide_eq_true ho,hc,tail,Bool.true_and]

/-- A checked cell for every point of the closed probability/count rectangle. -/
private theorem shortGrid_covers (w : ShortBand) (cs : List Column)
    (passed : gridCheck Column.right (shortColumnCheck w) 436 398 cs = true) {p d : ℝ} (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    ∃ (B : LowBox) (cap : ℕ), B.AcceptsShort w cap ∧
      p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000) ∧
      -d ∈ Icc ((B.dLo:ℝ)/1000) ((B.dHi:ℝ)/1000) := by
  obtain ⟨left,c,valid,pr⟩ := gridCheck_covers _ _ _ cs 398 (by decide) passed hp
  obtain ⟨l,h,leaf,disp⟩ := gridCheck_covers _ _ 445 c.ends 238 (by decide) valid
    (x:=-d) ⟨by push_cast; linarith only [hd.2],by push_cast; linarith only [hd.1]⟩
  exact ⟨c.box left l h,c.cap,of_decide_eq_true leaf,pr,disp⟩

private def upperCol399 : Column := ⟨399,20420,20430,1791,[445]⟩
private def upperCol409 : Column := ⟨409,20339,20421,526,[445]⟩
private def upperCol413 : Column := ⟨413,20309,20340,264,[334,445]⟩
private def upperCol415 : Column := ⟨415,20295,20310,181,[299,378,445]⟩
private def upperCol416 : Column := ⟨416,20288,20296,152,[293,361,445]⟩
private def upperCol418 : Column := ⟨418,20274,20289,126,[254,273,295,321,352,389,434,445]⟩
private def upperCol420 : Column := ⟨420,20261,20275,123,[255,275,298,325,358,397,445]⟩
private def upperCol422 : Column := ⟨422,20247,20262,129,[264,295,332,376,431,445]⟩
private def upperCol424 : Column := ⟨424,20235,20248,159,[298,374,445]⟩
private def upperCol427 : Column := ⟨427,20216,20236,230,[366,445]⟩
private def upperCol436 : Column := ⟨436,20165,20217,393,[445]⟩

private def upperColumns := [upperCol399,upperCol409,upperCol413,upperCol415,upperCol416,upperCol418,upperCol420,upperCol422,upperCol424,upperCol427,upperCol436]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checkedupper399 : shortColumnCheck .upper 398 upperCol399 = true := by decide +kernel
private theorem checkedupper409 : shortColumnCheck .upper 399 upperCol409 = true := by decide +kernel
private theorem checkedupper413 : shortColumnCheck .upper 409 upperCol413 = true := by decide +kernel
private theorem checkedupper415 : shortColumnCheck .upper 413 upperCol415 = true := by decide +kernel
private theorem checkedupper416 : shortColumnCheck .upper 415 upperCol416 = true := by decide +kernel
private theorem checkedupper418 : shortColumnCheck .upper 416 upperCol418 = true := by decide +kernel
private theorem checkedupper420 : shortColumnCheck .upper 418 upperCol420 = true := by decide +kernel
private theorem checkedupper422 : shortColumnCheck .upper 420 upperCol422 = true := by decide +kernel
private theorem checkedupper424 : shortColumnCheck .upper 422 upperCol424 = true := by decide +kernel
private theorem checkedupper427 : shortColumnCheck .upper 424 upperCol427 = true := by decide +kernel
private theorem checkedupper436 : shortColumnCheck .upper 427 upperCol436 = true := by decide +kernel

private theorem upperGrid : gridCheck Column.right (shortColumnCheck .upper) 436 398 upperColumns = true := by
  apply nextShortColumn checkedupper399 (by decide)
  apply nextShortColumn checkedupper409 (by decide)
  apply nextShortColumn checkedupper413 (by decide)
  apply nextShortColumn checkedupper415 (by decide)
  apply nextShortColumn checkedupper416 (by decide)
  apply nextShortColumn checkedupper418 (by decide)
  apply nextShortColumn checkedupper420 (by decide)
  apply nextShortColumn checkedupper422 (by decide)
  apply nextShortColumn checkedupper424 (by decide)
  apply nextShortColumn checkedupper427 (by decide)
  apply nextShortColumn checkedupper436 (by decide)
  rfl

/-- Every point of the continuous probability/count rectangle has a checked box. -/
theorem cell_cover_529 {p d : ℝ} (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    ∃ (B : LowBox) (cap : ℕ), B.AcceptsShort .upper cap ∧
      p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000) ∧
      -d ∈ Icc ((B.dLo:ℝ)/1000) ((B.dHi:ℝ)/1000) :=
  shortGrid_covers .upper upperColumns upperGrid hp hd

/-- A checked cell for every point of the closed probability/count rectangle. -/
theorem cell_cover_625 {p d : ℝ} (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    ∃ (B : LowBox) (cap : ℕ), B.Accepts625 cap ∧
      p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000) ∧
      -d ∈ Icc ((B.dLo:ℝ)/1000) ((B.dHi:ℝ)/1000) := by
  obtain ⟨B,cap,⟨lo,hi,sigma,m,capHi,price⟩,pr,disp⟩ := cell_cover_529 hp hd
  refine ⟨B,cap,⟨lo,hi,sigma,?_,capHi,price⟩,pr,disp⟩
  unfold LowBox.ShortMargin ShortBand.root ShortBand.weight at m
  unfold LowBox.Margin625
  linarith only [m,sq_nonneg B.costDistance,(Nat.cast_nonneg cap : (0:ℚ)≤cap)]

end BerryEsseen.StationaryPanels
