import Lean

/-!
Selected scalar calculations for Section 4.
Run with Lean 4.36.0. The file is independent of Mathlib and MAKH.
The first group consists of polynomial identities. The second also
checks inequalities in a linearly ordered commutative ring.
All geometry, differentiation and integration are external inputs.
-/
namespace SectionFour
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- In the manuscript q is r²ψ''/ψ and z is rp'. -/
theorem secondCost (p z u v : R) :
    (z + p^2 - p)*v^2 + p*(u-v^2) = p*u + (z+p^2-2*p)*v^2 := by
  grind

/-- Paired cancellation multiplied by p², with x,y the two values of ξ. -/
theorem pairedCancellation (x y p z : R) :
    (-p^2*x^2 + p*(x^2+y^2) + (z+p^2-2*p)*x^2)
    + (-p^2*y^2 + p*(x^2+y^2) + (z+p^2-2*p)*y^2)
      = z*(x^2+y^2) := by
  grind

/-- Correction cost from two directions, using p ≤ 2 and |β| ≤ 2. -/
theorem correction (d k : R) :
    2*(4*d*k + 2*(2*d*k+k^2) + 2*(2*d*k+k^2)) = 24*k*d+8*k^2 := by
  grind

/-- The signed pair. D denotes the increment, l the weight rate,
u the unweighted drift, v the weighted drift, and s2 the squared slope.
z is the penalty error before multiplication by D. -/
theorem signedPair (A N D l b s2 u v z e₁ e₂ g f : R) :
    D*(l*(2*A-2)-v-b*l*s2+z) + (2*A-2-u)
      - (2*N-2*(1+g)-(u+D*v+f)) - e₁ - e₂ =
    2*((1+l*D)*A-N)-D*(2*l+b*l*s2)+D*z+(-e₁-e₂)+(2*g+f) := by
  grind

/-- Exact remainder in the common bound. A = 24k + 8k²,
u = r d², v = d²/L, e and f are the endpoint and drift constants. -/
theorem errorRemainder (A e f d u v : R) :
    (2*e+2*f+2+A)*(1+d+u+v)
      - (A*(1+d)+2*e*(1+d+u)+2*f*(1+d)+(2+f)*v)
      = 2*(1+d)+(2*f+2+A)*u+(2*e+f+A)*v := by
  grind

/-- Polarization of the weighted penalty. Here a = P(Z_X)/r²,
m is the normalized mixed pairing and c = P(Z)/r². -/
theorem mixedCost (x p β a m c u v t : R) :
    x^2+2*p*x*(u+t*v)+p*(a+2*t*m+t^2*c)+β*(u+t*v)^2 =
    (x^2+2*p*x*u+p*a+β*u^2) + 2*t*(p*x*v+p*m+β*u*v)
       + t^2*(p*c+β*v^2) := by
  grind

/-- Pointwise polarization of a symmetric form written slot by slot. -/
theorem mixedEndpoint (a m c : R) :
    (a+2*m+c)-(a-2*m+c) = 4*m := by
  grind

/-- The Euler residual at a fixed parameter, written in one component. -/
theorem eulerResidual (p L B h a t : R) :
    p*L*((1+B)*h-B*a*t)-p*L*h = p*L*B*(h-a*t) := by
  grind

/-- Combining the curve error and the error at the origin.
The Hessian part has been relaxed from (3C+p)/2 to 3C+2. -/
theorem integratedRemainder (L B C r ε v m : R) :
    2*L*B*(m*r*ε)*v*r+(2*B+3*C+2)*L*(m*r*ε)^2 =
    (2*B*m*v+(2*B+3*C+2)*m^2*ε)*L*r^2*ε := by
  grind

section Ordered
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- The squared Cauchy bound for the two real components. -/
theorem pairedSlope (x y : R) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  have h : 0 ≤ (x-y)^2 := OrderedRing.sq_nonneg
  grind

/-- Young's inequality for one component, with denominators cleared. -/
theorem youngComponent (C b l x : R) (hl : 0 ≤ l) (hb : 2*C^2 ≤ b) :
    4*C*l*x ≤ 2*b*l*x^2+l := by
  have h₁ : 0 ≤ l*(2*C*x-1)^2 := OrderedRing.mul_nonneg hl OrderedRing.sq_nonneg
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hb
    (OrderedRing.mul_nonneg hl (OrderedRing.sq_nonneg (a:=x)))
  grind

/-- The upper bound for twice the normalized excess in (4.17).
x,y are the absolute component slopes, z = (r+L⁻¹)d². -/
theorem absorb (C b l x y z : R) (hC : 0 ≤ C)
    (hl : 2*(C+1) ≤ l) (hb : 2*C^2 ≤ b) (hz : C*z ≤ 1) :
    2*(-2*l-b*l*(x^2+y^2)+C*(1+l*(x+y)+z)) ≤ -2*l-b*l*(x^2+y^2) := by
  have hl₀ : 0 ≤ l := by grind
  have hx := youngComponent C b l x hl₀ hb
  have hy := youngComponent C b l y hl₀ hb
  grind

/-- The two cases after testing a positive semidefinite form on
(c,-b) for c > 0 and (2b,-(1+a)) for c = 0. -/
theorem polar (a b c : R) (hc : 0 ≤ c)
    (hq : ∀ x y : R, 0 ≤ a*x^2+2*b*x*y+c*y^2) : b^2 ≤ a*c := by
  by_cases hz : c = 0
  · have he := hq (2*b) (-(1+a))
    subst c
    grind
  · have hp : 0 < c := by grind
    have he := hq c (-b)
    apply Classical.byContradiction; intro h
    have hlt : a*c < b^2 := by grind
    have hmul := OrderedRing.mul_lt_mul_of_pos_left hlt hp
    grind

/-- The final division by the positive increment, with no division
inside the ring. -/
theorem closeScale (p D C ε : R) (hD : 0 < D)
    (h : 2*D ≤ p*D+2*C*ε*D) : 2-p ≤ 2*C*ε := by
  apply Classical.byContradiction; intro hneg
  have hlt : 2*C*ε < 2-p := by grind
  have hmul := OrderedRing.mul_lt_mul_of_pos_right hlt hD
  grind


/-- The three normalized error bounds imply the common upper bound,
with u = r d² and v = L⁻¹ d². Only R₁ has a one-sided estimate. -/
theorem mergeErrors (A e f d u v R₁ R₂ R₃ : R)
    (hA : 0 ≤ A) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : R₁ ≤ A*(1+d)) (h₂ : R₂ ≤ 2*e*(1+d+u))
    (h₃ : R₃ ≤ 2*f*(1+d)+(2+f)*v) :
    R₁+R₂+R₃ ≤ (2*e+2*f+2+A)*(1+d+u+v) := by
  have h₄ : 0 ≤ (2*f+2+A)*u := OrderedRing.mul_nonneg (by grind) hu
  have h₅ : 0 ≤ (2*e+f+A)*v := OrderedRing.mul_nonneg (by grind) hv
  have hid := errorRemainder A e f d u v
  grind

/-- From the signed identity and the three individual normalized
estimates to the paired comparison. Here d = l*(x+y) and D > 0.
The upper bound on C*(u+v) is imposed only after the weight is fixed. -/
theorem pairedComparison (A e f d u v R₁ R₂ R₃ C b l x y D Q a N : R)
    (hA : 0 ≤ A) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : R₁ ≤ A*(1+d)) (h₂ : R₂ ≤ 2*e*(1+d+u))
    (h₃ : R₃ ≤ 2*f*(1+d)+(2+f)*v)
    (hC : C = 2*e+2*f+2+A) (hslope : d = l*(x+y))
    (hl : 2*(C+1) ≤ l) (hb : 2*C^2 ≤ b) (hsmall : C*(u+v) ≤ 1)
    (hD : 0 < D) (hq : 0 ≤ Q)
    (hid : Q = 2*((1+l*D)*a-N) + D*(-2*l-b*l*(x^2+y^2)+(R₁+R₂+R₃))) :
    0 ≤ Q ∧ Q ≤ 2*((1+l*D)*a-N) := by
  have hsum := mergeErrors A e f d u v R₁ R₂ R₃ hA he hf hd hu hv h₁ h₂ h₃
  rw [← hC,hslope] at hsum
  have hc : 0 ≤ C := by grind
  have ha := absorb C b l x y (u+v) hc hl hb hsmall
  have hl₀ : 0 ≤ l := by grind
  have hb₀ : 0 ≤ b := by
    have hp : 0 ≤ C^2 := OrderedRing.sq_nonneg
    grind
  have hsq : 0 ≤ x^2+y^2 := by
    have hx : 0 ≤ x^2 := OrderedRing.sq_nonneg
    have hy : 0 ≤ y^2 := OrderedRing.sq_nonneg
    grind
  have hb₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb₀ hl₀) hsq
  have hn : -2*l-b*l*(x^2+y^2)+(R₁+R₂+R₃) ≤ 0 := by grind
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hn (show 0 ≤ D by grind)
  exact ⟨hq, by grind⟩

end Ordered
#print axioms secondCost
#print axioms pairedCancellation
#print axioms correction
#print axioms signedPair
#print axioms errorRemainder
#print axioms mixedCost
#print axioms mixedEndpoint
#print axioms eulerResidual
#print axioms integratedRemainder
#print axioms pairedSlope
#print axioms youngComponent
#print axioms absorb
#print axioms mergeErrors
#print axioms pairedComparison
#print axioms polar
#print axioms closeScale
end SectionFour
