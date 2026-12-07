module

public import BerryEsseen.Analysis.ConditionalMeanK1

/-! Rational rectangle bounds for conditional means, joint products and the signed defect. -/

@[expose] public section

namespace BerryEsseen.Floor40LeftResources

def condMeanKQ (p v : ℚ) : ℚ :=
  (1 - 2 * p) * (((3 / 2) * v ^ 3 - v ^ 2) / (p * (1 - p)) - 3 * v ^ 3 + v ^ 2 + 3 * v)

def kExactKernelPolyQ (x a t : ℚ) : ℚ :=
  x ^ 2 + 2 * a * x + 3 * a ^ 2 - 3 - (3 / 2) * t * (x + 2 * a)

def kExactRectMaxQ (xl xu al au t : ℚ) : ℚ :=
  max (max (kExactKernelPolyQ xl al t) (kExactKernelPolyQ xl au t))
      (max (kExactKernelPolyQ xu al t) (kExactKernelPolyQ xu au t))

def clipIccQ (lo hi z : ℚ) : ℚ := max lo (min hi z)

def kExactRectMinQ (xl xu al au t : ℚ) : ℚ :=
  min (kExactKernelPolyQ (clipIccQ xl xu (3 * t / 8)) (clipIccQ al au (3 * t / 8)) t)
    (min
      (min (kExactKernelPolyQ xl (clipIccQ al au (t / 2 - xl / 3)) t)
           (kExactKernelPolyQ xu (clipIccQ al au (t / 2 - xu / 3)) t))
      (min (kExactKernelPolyQ (clipIccQ xl xu (3 * t / 4 - al)) al t)
           (kExactKernelPolyQ (clipIccQ xl xu (3 * t / 4 - au)) au t)))

def monomialBernstein4Q (deg : ℕ) (L U : ℚ) (i : Fin 5) : ℚ :=
  match deg, i.val with
  | 0, _ => 1
  | 1, 0 => L
  | 1, 1 => (3 * L + U) / 4
  | 1, 2 => (L + U) / 2
  | 1, 3 => (L + 3 * U) / 4
  | 1, _ => U
  | 2, 0 => L ^ 2
  | 2, 1 => (L ^ 2 + L * U) / 2
  | 2, 2 => (L ^ 2 + 4 * L * U + U ^ 2) / 6
  | 2, 3 => (L * U + U ^ 2) / 2
  | 2, _ => U ^ 2
  | 3, 0 => L ^ 3
  | 3, 1 => (L ^ 3 + 3 * L ^ 2 * U) / 4
  | 3, 2 => (L ^ 2 * U + L * U ^ 2) / 2
  | 3, 3 => (3 * L * U ^ 2 + U ^ 3) / 4
  | 3, _ => U ^ 3
  | 4, 0 => L ^ 4
  | 4, 1 => L ^ 3 * U
  | 4, 2 => L ^ 2 * U ^ 2
  | 4, 3 => L * U ^ 3
  | 4, _ => U ^ 4
  | _, _ => 0

def maxOver5Q (f : Fin 5 → ℚ) : ℚ :=
  max (max (f 0) (f 1)) (max (f 2) (max (f 3) (f 4)))

def centralBernsteinCoeffQ (Al Au Bl Bu rho : ℚ) (i j : Fin 5) : ℚ :=
  let p1 := (1 / 3) * (monomialBernstein4Q 0 Al Au i * monomialBernstein4Q 3 Bl Bu j) +
    (1 / 2) * (monomialBernstein4Q 1 Al Au i * monomialBernstein4Q 2 Bl Bu j) -
    (1 / 6) * (monomialBernstein4Q 3 Al Au i * monomialBernstein4Q 0 Bl Bu j)
  let p2 := (1 / 4) * (monomialBernstein4Q 0 Al Au i * monomialBernstein4Q 4 Bl Bu j) +
    (1 / 3) * (monomialBernstein4Q 1 Al Au i * monomialBernstein4Q 3 Bl Bu j) -
    (1 / 12) * (monomialBernstein4Q 4 Al Au i * monomialBernstein4Q 0 Bl Bu j)
  rho * p1 - p2

def centralEnvelopeGQ (Al Au Bl Bu ml mu rho : ℚ) : ℚ :=
  maxOver5Q fun i => maxOver5Q fun j =>
    let b := centralBernsteinCoeffQ Al Au Bl Bu rho i j
    max (ml * b) (mu * b)

def jointProductUpperQ (b0 b1 g0 g1 : ℚ) : ℚ :=
  max (max (b0 * g0) (b0 * g1)) (max (b1 * g0) (b1 * g1))

def signedRhoBetaLowerQ (r0 r1 b0 : ℚ) : ℚ := min (r0 * b0) (r1 * b0)
def signedRhoBetaUpperQ (r0 r1 b1 : ℚ) : ℚ := max (r0 * b1) (r1 * b1)
def intervalAbsLowerQ (a b : ℚ) : ℚ := max 0 (max a (-b))

def signedCellDefectLowerQ (r0 r1 b0 b1 g0 g1 : ℚ) : ℚ :=
  intervalAbsLowerQ (g0 - signedRhoBetaUpperQ r0 r1 b1)
    (g1 - signedRhoBetaLowerQ r0 r1 b0)

end BerryEsseen.Floor40LeftResources
