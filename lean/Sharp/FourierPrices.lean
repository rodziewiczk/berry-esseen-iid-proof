module

public import Sharp.RationalRoot

/-! Rational constants in the low-frequency integral for n > 2.
All square roots are rounded in the same direction as in gaussian_low. -/

@[expose] public section
namespace Sharp.LowFrequency

def quadraticMaximum (lo hi slope curvature : ℚ) : ℚ :=
  let t := min hi (max lo (slope/(2*curvature)))
  t*(slope-curvature*t)

def fifthPrice (radius fourth lo hi : ℚ) : ℚ :=
  let r := max radius (2*hi)
  let slope := 10-2*fourth
  (r*(fourth-1) + max (quadraticMaximum lo hi slope (r-hi))
    (quadraticMaximum lo hi (-slope) (r+lo)))/120

def fourthPrice (fourth lo : ℚ) : ℚ := max |3-fourth| |2-lo^2| / 24

def sixthPrice (radius fourth : ℚ) : ℚ :=
  let L := radius^2
  let M := min fourth L
  if 1 < radius then L*M-(L-M)^2/(L-1) else 1

def cutoff : ℚ := 4/5

def taylorError (radius fourth skew : ℚ) : ℚ :=
  sixthPrice radius fourth/720 + skew^2/72 + (1/2+skew^2*cutoff^2/36)^3/6

def leadingNorm (a z : ℚ) : ℚ := RationalRoot.upper (a^2+cutoff^2*z^2)

def cellDamping (radius fourth : ℚ) : ℚ :=
  let a := (min fourth (radius^2)+3)/12
  1/2-cutoff^2*max 0 (a/2-(1-a*cutoff^2)^2/4)

structure IntegralPrices where
  constant : ℚ
  slope : ℚ
  remainder : ℚ

def pricesAt (n : ℕ) (radius fourth lo hi : ℚ) : IntegralPrices :=
  let I := RationalRoot.upper (11/7)
  let ratio := (n:ℚ)/((n:ℚ)-1)
  let factor := ratio*RationalRoot.upper ratio
  let A := fourthPrice fourth lo
  let Z := fifthPrice radius fourth lo hi
  let E := taylorError radius fourth hi
  let B := leadingNorm A Z+cutoff^2*E
  let rate := cellDamping radius fourth*(1-2/(n:ℚ))
  ⟨factor*(I*(Z+A*hi/2))+251/17280*hi^3,
   factor*I*A+251/4800*hi^2,
   E/(2*(((n:ℚ)-1)/(2*n))^2)+B^2/(2*rate^3)⟩

abbrev prices := pricesAt 15

end Sharp.LowFrequency
