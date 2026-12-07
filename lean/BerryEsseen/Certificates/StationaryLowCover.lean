module

public import BerryEsseen.Certificates.StationaryLowPanels

/-! # Finite comparison boxes at the smaller sample sizes

The columns run from probability 398/1000 through 436/1000. Their displacement
cuts start at 238/1000 and end at 445/1000. Columns farther from the Esseen
weight need fewer cuts because the first-order coefficient is already smaller.
Each leaf checks its full integral and the inequality that pays for it.
-/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

private def gridCheck {A : Type} (right : A → ℕ) (test : ℕ → A → Bool)
    (last left : ℕ) : List A → Bool
  | [] => decide (left = last)
  | a :: as => decide (left < right a) && test left a && gridCheck right test last (right a) as

/-- Adjacent closed intervals cover their endpoints, including a shared cut. -/
private theorem gridCheck_covers {A : Type} (right : A → ℕ) (test : ℕ → A → Bool)
    (last : ℕ) {x : ℝ} (xs : List A) (left : ℕ) (nonempty : left < last)
    (pass : gridCheck right test last left xs = true)
    (hx : x ∈ Icc ((left:ℝ)/1000) ((last:ℝ)/1000)) :
    ∃ (l : ℕ) (a : A), test l a = true ∧ x ∈ Icc ((l:ℝ)/1000) ((right a:ℝ)/1000) := by
  induction xs generalizing left with
  | nil =>
    simp only [gridCheck,decide_eq_true_eq] at pass
    omega
  | cons b bs ih =>
    simp only [gridCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
    by_cases cut : x ≤ (right b:ℝ)/1000
    · exact ⟨left,b,pass.1.2,hx.1,cut⟩
    · have lt : right b < last := by
        apply (Nat.cast_lt (α:=ℝ)).mp
        linarith only [hx.2,lt_of_not_ge cut]
      exact ih (right b) lt pass.2 ⟨(lt_of_not_ge cut).le,hx.2⟩

private structure Column where
  right : ℕ
  sLo : ℕ
  sHi : ℕ
  cap : ℕ
  ends : List ℕ

private def Column.box (c : Column) (left dLo dHi : ℕ) : LowBox :=
  ⟨left,c.right,dLo,dHi,c.sLo,c.sHi⟩

def LowBox.Accepts (B : LowBox) (cap : ℕ) : Prop :=
  398 ≤ B.pLo ∧ B.pHi ≤ 436 ∧ B.SigmaValid ∧ B.Margin cap ∧ cap ≤ 2000 ∧
    100*lowTotal B 876 ≤ (cap:ℤ)*96*prawitzGridScale

instance (B : LowBox) (cap : ℕ) : Decidable (B.Accepts cap) := by
  unfold LowBox.Accepts
  infer_instance

private def columnCheck (left : ℕ) (c : Column) :=
  gridCheck id (fun l h => decide ((c.box left l h).Accepts c.cap)) 445 238 c.ends

private def col405 : Column := ⟨405,20371,20430,1376,[445]⟩
private def col412 : Column := ⟨412,20317,20372,437,[341,445]⟩
private def col415 : Column := ⟨415,20295,20318,235,[263,289,341,393,445]⟩
private def col416 : Column := ⟨416,20288,20296,191,[263,289,315,341,393,445]⟩
private def col417 : Column := ⟨417,20281,20289,167,[263,289,315,341,393,445]⟩
private def col418 : Column := ⟨418,20274,20282,150,[250,263,276,289,302,315,341,367,393,445]⟩
private def col419 : Column := ⟨419,20267,20275,145,[244,250,263,276,289,302,315,341,367,393,419,445]⟩
private def col420 : Column := ⟨420,20261,20268,145,[250,263,276,289,302,315,341,367,393,445]⟩
private def col421 : Column := ⟨421,20254,20262,153,[250,263,289,315,341,367,393,445]⟩
private def col422 : Column := ⟨422,20247,20255,174,[263,289,315,341,393,445]⟩
private def col423 : Column := ⟨423,20241,20248,202,[263,289,315,341,393,445]⟩
private def col426 : Column := ⟨426,20222,20242,249,[289,341,445]⟩
private def col436 : Column := ⟨436,20165,20223,461,[445]⟩

private def columns := [col405,col412,col415,col416,col417,col418,col419,col420,col421,col422,col423,col426,col436]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked405 : columnCheck 398 col405 = true := by decide +kernel
private theorem checked412 : columnCheck 405 col412 = true := by decide +kernel
private theorem checked415 : columnCheck 412 col415 = true := by decide +kernel
private theorem checked416 : columnCheck 415 col416 = true := by decide +kernel
private theorem checked417 : columnCheck 416 col417 = true := by decide +kernel
private theorem checked418 : columnCheck 417 col418 = true := by decide +kernel
private theorem checked419 : columnCheck 418 col419 = true := by decide +kernel
private theorem checked420 : columnCheck 419 col420 = true := by decide +kernel
private theorem checked421 : columnCheck 420 col421 = true := by decide +kernel
private theorem checked422 : columnCheck 421 col422 = true := by decide +kernel
private theorem checked423 : columnCheck 422 col423 = true := by decide +kernel
private theorem checked426 : columnCheck 423 col426 = true := by decide +kernel
private theorem checked436 : columnCheck 426 col436 = true := by decide +kernel

private theorem nextColumn {left : ℕ} {c : Column} {cs : List Column}
    (hc : columnCheck left c = true) (ho : left < c.right)
    (tail : gridCheck Column.right columnCheck 436 c.right cs = true) :
    gridCheck Column.right columnCheck 436 left (c::cs) = true := by
  simp only [gridCheck,decide_eq_true ho,hc,tail,Bool.true_and]

private theorem grid_checked : gridCheck Column.right columnCheck 436 398 columns = true := by
  apply nextColumn checked405 (by decide)
  apply nextColumn checked412 (by decide)
  apply nextColumn checked415 (by decide)
  apply nextColumn checked416 (by decide)
  apply nextColumn checked417 (by decide)
  apply nextColumn checked418 (by decide)
  apply nextColumn checked419 (by decide)
  apply nextColumn checked420 (by decide)
  apply nextColumn checked421 (by decide)
  apply nextColumn checked422 (by decide)
  apply nextColumn checked423 (by decide)
  apply nextColumn checked426 (by decide)
  apply nextColumn checked436 (by decide)
  rfl

/-- A checked cell for every point of the closed probability/count rectangle. -/
theorem low_cell_cover {p d : ℝ} (hp : p ∈ Icc (398/1000:ℝ) (436/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    ∃ (B : LowBox) (cap : ℕ), B.Accepts cap ∧
      p ∈ Icc ((B.pLo:ℝ)/1000) ((B.pHi:ℝ)/1000) ∧
      -d ∈ Icc ((B.dLo:ℝ)/1000) ((B.dHi:ℝ)/1000) := by
  obtain ⟨left,c,valid,pr⟩ := gridCheck_covers _ _ _ columns 398 (by decide) grid_checked hp
  obtain ⟨l,h,leaf,disp⟩ := gridCheck_covers _ _ 445 c.ends 238 (by decide) valid
    (x:=-d) ⟨by push_cast; linarith only [hd.2],by push_cast; linarith only [hd.1]⟩
  exact ⟨c.box left l h,c.cap,of_decide_eq_true leaf,pr,disp⟩

end BerryEsseen.StationaryPanels
