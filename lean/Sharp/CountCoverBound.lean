module

public import Sharp.CountLeafCertificate
public import Sharp.CoveredDiscrepancy

/-! Each rectangle selected by the count cover must have a certificate
for this parent. Checking the rectangle itself also checks its count,
probability, phase and polynomial witness when looking it up by index. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp

deriving instance DecidableEq for Quartic
deriving instance DecidableEq for Cluster
deriving instance DecidableEq for Phase
deriving instance DecidableEq for CountRectangle

structure CertifiedRectangle (d : CountDomain) (n : ℕ := 15) where
  row : CountRectangle
  certificate : CountLeafCertificate row d n

def CountCover.checkLeaves {n : ℕ} (c : CountCover) (lookup : ℕ → Option (CertifiedRectangle c.domain n)) : Bool :=
  c.slabs.all (fun s => s.rectangles.all fun r =>
    match lookup r.row with
    | none => false
    | some leaf => decide (leaf.row = r))

theorem CountCover.cdf_bound {n : ℕ} {c : CountCover} (covered : c.check n)
    {lookup : ℕ → Option (CertifiedRectangle c.domain n)} (leaves : c.checkLeaves lookup)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P) (h : c.domain.Realizes n P H) :
    closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - gaussianCDF (H/Real.sqrt n) ≤
      esseenConstant*thirdAbsoluteMoment P/Real.sqrt n := by
  apply c.bound_at_threshold covered law h.mass h.threshold h.total
  intro slab member r rr u hp hu coord phase
  have hit := List.all_eq_true.mp (List.all_eq_true.mp leaves slab member) r rr
  cases found : lookup r.row with
  | none => simp [found] at hit
  | some leaf =>
    have same : leaf.row = r := of_decide_eq_true (by simpa only [found] using hit)
    subst r
    have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp covered).1).1
    exact leaf.certificate.sound valid law h hp hu coord phase

end Sharp
