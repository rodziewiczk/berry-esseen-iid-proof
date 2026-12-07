module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Collecting the conservation identities

This is only the scalar calculation. Its displayed integral, score and payoff
premises must be established for the same law before applying it.
-/

@[expose] public section

namespace BerryEsseen

/-- Equating the gap and direct evaluations of A and substituting weighted
contact and the signed-quadratic payoff identity gives the raw remainder.
The actual-law theorem supplies every equality in this statement. -/
theorem contact_conservation_algebra
    {n s C rho beta gamma phi H F Phi M T A J J1 J2 L K1 Kq M4 eps E : ℝ}
    (hs : 0 < s) (hsn : s^2 = n)
    (hgap : A = phi*J/(2*s) +
      (3*C*beta*J/2 + (H*phi+3*C*rho)*J1 - 3*C*J2)/(n*s) - L)
    (hdirect : A = F-gamma*phi/(2*s) + (H*phi*(3-M4)/6+C*Kq)/(n*s)-T)
    (hweighted : M+phi = -gamma*H*phi/(2*n)+C*K1/n)
    (hpayoff : T-Phi = -eps/2-gamma*phi/(3*s)+(H/s)*(M+phi)-(H/s)^2*(F-Phi))
    (hscore : s*(F-Phi) = C*rho)
    (hE : E = -(n*s/2)*eps) :
    C*(3*beta*J/2+3*rho*J1-3*J2-Kq) +
      H*(C*K1+phi*(J1+(M4-3)/6)) - H^2*(C*rho+gamma*phi/2)+E =
      n*C*rho-n*phi*(gamma+3*J)/6+n*s*L := by
  subst n
  have hs0 := hs.ne'
  have hF : F = Phi+C*rho/s := by
    have hF0 : F-Phi = C*rho/s := (eq_div_iff hs0).2 (by nlinarith [hscore])
    linarith
  rw [hweighted, hF] at hpayoff
  have hT : T = Phi + (-eps/2-gamma*phi/(3*s)+
      (H/s)*(-gamma*H*phi/(2*s^2)+C*K1/s^2)-(H/s)^2*(C*rho/s)) := by
    linarith [hpayoff]
  rw [hgap, hF, hT] at hdirect
  rw [hE]
  linear_combination (norm := (field_simp [hs0]; ring_nf)) (s^3) * hdirect

end BerryEsseen
