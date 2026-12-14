import Lean

/-!
Scalar checks for Section 5. Lean 4.36.0, independent of MAKH and Mathlib.
The geometric, analytic and spectral inputs are supplied in the paper
and in the v6 declarations listed in the companion cross-reference.
In identities with fractions, denominators have been cleared.
-/
namespace SectionFive
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Coefficient of the variable part of the frozen defect. -/
theorem freezeCoefficient (u B H s : R) :
    u*B*(1+H+B*(1+H))*s+B*s+B*H*s =
    (B+u*(B+B^2))*(1+H)*s := by
  grind

/-- For the barrier k(1-|y|²), the magnitude of the Hessian is 2k.
The real dimension is 2n. -/
theorem barrierTrace (n l k μ : R) (h : 4*n*l*k = μ) :
    l*(2*n)*(2*k) = μ ∧ l*(2*n)*(-2*k) = -μ := by
  grind

/-- Evaluation of the rescaled polynomial at x=s*y. -/
theorem updatePolynomial (s y v p H : R) :
    2*s^2*v + 2*s*p*(s*y) + H*(s*y)^2 =
      s^2*(2*v+2*p*y+H*y^2) := by
  grind

/-- The contribution from the upper endpoint of the finite sum
has negative sign in the formula for E_k. -/
theorem sumIdentity (E e₀ eₖ A m : R)
    (h : 2*(E-e₀) = (E-eₖ)+2*A*m) :
    E = 2*e₀-eₖ+2*A*m := by
  grind

/-- Both quadratic expansions have been multiplied by two. -/
theorem centralDifference (a b h H : R) :
    (2*a+2*h*b+h^2*H)+(2*a-2*h*b+h^2*H)-4*a = 2*h^2*H := by
  grind

/-- Separate H from the constant part of the bound.
c=2 Cg CE Aθ Cfr and r=1/(1-θ). -/
theorem splitUnknown (b c I r s H : R) :
    b+c*(I+r*s*(1+H)) = (b+c*(I+r*s))+(c*r)*s*H := by
  grind

/-- Product rule with p=ζ'/s, t=ζ'', and z · DQ = 2Q. -/
theorem radialCoefficient (p t Q zDQ : R) (h : zDQ = 2*Q) :
    2*zDQ*p+Q*(t+p) = Q*(t+5*p) := by
  grind

/-- A positive scaling δ and the unit axis for the metric 2I.
u is the squared coordinate length of the unit vector. -/
theorem unitAxis (δ u S : R) (hu : 2*u=1) :
    δ*u*(2*S) = δ*S := by
  grind

section Ordered
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Use minimizers at the two inputs, in opposite orders.
p and q are the two minimum values, a is the first plane at the
second input and b is the second plane at the first input. -/
theorem minimumSlopes (p q a b lo hi : R)
    (hp : p ≤ b) (hq : q ≤ a) (hl : lo ≤ q-b) (hu : a-p ≤ hi) :
    lo ≤ q-p ∧ q-p ≤ hi := by
  grind

/-- Apply the minimizing plane at the convex combination and its
two supporting inequalities at the endpoints. -/
theorem minimumConcave (p q a b t : R) (hp : p ≤ a) (hq : q ≤ b)
    (hl : 0 ≤ t) (hr : t ≤ 1) :
    t*p + (1-t)*q ≤ t*a + (1-t)*b := by
  have ht : 0 ≤ 1-t := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hp hl
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hq ht
  grind

/-- A single constant on both terms is valid even though the
original modulus enters with coefficient one. -/
theorem freezeBound (u B H s w : R) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hs : 0 ≤ s) (hw : 0 ≤ w) (hc : 1 ≤ B+u*(B+B^2)) :
    w+B*s+u*B*(1+H+B*(1+H))*s ≤
      (B+u*(B+B^2))*(w+(1+H)*s) := by
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hB hH) hs
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hc hw
  have hi := freezeCoefficient u B H s
  grind

/-- Sign of the two barriers for increasing elliptic operators. -/
theorem comparisonSigns (f plus minus μ : R)
    (hl : -μ ≤ f) (hu : f ≤ μ) (hp : μ ≤ f-plus) (hm : μ ≤ minus-f) :
    plus ≤ 0 ∧ 0 ≤ minus := by
  grind

/-- r=CE θ^ν, v is the normalized error on the smaller ball. -/
theorem contraction (v r e A μ : R) (he : 0 ≤ e) (hr : 2*r ≤ 1)
    (hv : v ≤ A*μ+r*e) : 2*v ≤ e+2*A*μ := by
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hr he
  grind

theorem partialSum (E e₀ eₖ A m M : R) (hₖ : 0 ≤ eₖ) (ha : 0 ≤ A)
    (hm : m ≤ M) (h : 2*(E-e₀) = (E-eₖ)+2*A*m) :
    E ≤ 2*e₀+2*A*M := by
  have hlo := OrderedRing.mul_le_mul_of_nonneg_left hm ha
  have he := sumIdentity E e₀ eₖ A m h
  grind

/-- The geometric conversion factor g must enter before selecting s. -/
theorem absorb (H b c g s : R) (hH : 0 ≤ H) (hs : 0 ≤ s)
    (hsmall : (1+2*(g*c))*s ≤ 1) (h : H ≤ b+g*c*s*H) :
    H ≤ 2*b := by
  have hl : 2*(g*c)*s ≤ 1 := by grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hl hH
  grind

/-- One step of domination by a common error sequence. -/
theorem errorMajorant (e f E F A μ m : R) (ha : 0 ≤ A) (he : e ≤ E)
    (hm : μ ≤ m) (hf : 2*f = e+2*A*μ) (hF : 2*F = E+2*A*m) :
    f ≤ F := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left hm ha
  grind

/-- At radius s/2, the central difference divides by (s/4)².
The four values carry weights 1,1,2 and have bound 2e s². -/
theorem overlap (e s d : R) (hs : 0 < s)
    (h : s^2*d ≤ 16*(1+1+2)*(2*e*s^2)) : d ≤ 128*e := by
  apply Classical.byContradiction
  intro hbad
  have hlt : 128*e < d := by grind
  have h₁ := OrderedRing.mul_lt_mul_of_pos_left hlt (OrderedRing.mul_pos hs hs)
  grind

/-- Combine the estimates at the two centers with the overlap. -/
theorem uniformTail (d x y m e C T : R) (hx : x ≤ C*T) (hy : y ≤ C*T)
    (hm : m ≤ 128*e) (he : e ≤ T) (hd : d ≤ x+m+y) :
    d ≤ (2*C+128)*T := by
  grind

/-- Each endpoint selects at most one annular index. -/
theorem logModulus (L w δ x y d : R) (hw : 0 ≤ w) (hδ : 0 ≤ δ)
    (hx : x ≤ L*w) (hy : y ≤ L*w) (hd : d ≤ 2*δ*(x+y))
    (h : 2*δ*(2*L) ≤ 1) : d ≤ w := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right h hw
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left
    (show x+y ≤ 2*L*w by grind) hδ
  grind

/-- δ=aδ₀, with a ≤ min(1,K,T-n) and δ₀=1/(2(1+B+C)). -/
theorem fixedAmplitude (a δ₀ B C K T n : R) (ha : 0 < a)
    (hd : 0 < δ₀) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ht : 2*δ₀*(1+B+C)=1) (h₁ : a ≤ 1) (hk : a ≤ K) (hT : a ≤ T-n) :
    0 < a*δ₀ ∧ 2*(a*δ₀)*B ≤ 1 ∧ 2*(a*δ₀)*C ≤ 1 ∧
    2*(a*δ₀)*B ≤ K ∧ n+(a*δ₀)*B ≤ T := by
  have hpos := OrderedRing.mul_pos ha hd
  have hn : 0 ≤ a*δ₀ := by grind
  have hB := OrderedRing.mul_nonneg hn hb
  have hC := OrderedRing.mul_nonneg hn hc
  have h := congrArg (fun x => a*x) ht
  grind

end Ordered
#print axioms freezeCoefficient
#print axioms barrierTrace
#print axioms updatePolynomial
#print axioms sumIdentity
#print axioms centralDifference
#print axioms splitUnknown
#print axioms radialCoefficient
#print axioms unitAxis
#print axioms minimumSlopes
#print axioms minimumConcave
#print axioms freezeBound
#print axioms comparisonSigns
#print axioms contraction
#print axioms partialSum
#print axioms absorb
#print axioms errorMajorant
#print axioms overlap
#print axioms uniformTail
#print axioms logModulus
#print axioms fixedAmplitude
end SectionFive
