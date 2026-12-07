module

public import Mathlib.Basic.Real.Basic

/-! # Quantities in the archimedean comparison bound -/

@[expose] public section

/-- The bound on the denominator exponent of a glued product form, summed over the
infinite places. The positive column sum and the tail contribution bound the
two parts of the exponent. -/
abbrev Exchange.gluingDenominatorExponentBound
    (infinitePlaces m positiveColumnSum tail gap : ℕ) : ℕ :=
  infinitePlaces * (3 * m * positiveColumnSum + tail * (tail * gap))

/-- The logarithmic allowance for the carrier, used in the archimedean bound
for the first-factor series. -/
noncomputable abbrev ThetaLift.carrierArchLogBound
    (infinitePlaces steps : ℕ) (height logHeight : ℝ) : ℝ :=
  (infinitePlaces : ℝ) * steps * height * logHeight ^ 2
