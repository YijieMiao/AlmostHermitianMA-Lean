import Lean

/-!
Scalar identities in Section 3, independent of the MAKH build.
Run with Lean 4.36.0. No Mathlib or project imports are needed.

These are polynomial identities over a commutative ring. The application
in the manuscript uses real scalars. Positivity, geometric bounds, and
the limiting arguments are separate from these algebraic checks.
-/

namespace SectionThree
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The coefficient of the projected length squared, multiplied by c²,
with c t = λ D. Here l denotes λ and b denotes b_∇. -/
theorem coefficient (p q t b l D c : R) (ht : c*t = l*D) :
    c^2 * ((2*p + (q-p))*t^2 - 2*p^2*t^2) + p^2*(l^2-b*l)*D^2 =
    c^2 * (p+q-p^2)*t^2 - b*l*p^2*D^2 := by
  have he : c^2*t^2 = l^2*D^2 := by
    calc
      _ = (c*t)^2 := by grind
      _ = (l*D)^2 := by rw [ht]
      _ = _ := by grind
  grind

/-- Paired real variations after summing u₁² + u₂² = s².
s is the projected length and ν is b_∇/λ. -/
theorem paired (p q t s G r ν : R) :
    2*p*(t*s+G*r)^2 + ((q-p)-2*p^2+(1-ν)*p^2)*t^2*s^2 + 2*G*r^2 =
    ((p+q-p^2)*t^2-ν*p^2*t^2)*s^2 + 4*p*G*r*t*s + (2*p*G^2+2*G)*r^2 := by
  grind

/-- The drift bound comes from transport followed by polarization.
u is the norm of the velocity mismatch in the unitary frame. -/
theorem drift (M r u : R) :
    r*(M*r+2*M*(u+M*r)) = (M+2*M^2)*r^2 + 2*M*r*u := by
  grind

/-- The difference between the simplified bound and the sum of the
paired frame error, the drift and the background term is nonnegative
for 0 ≤ p ≤ 1 and nonnegative G, r, t, s. -/
theorem absorptionRemainder (p G r t s l : R) :
    ((2*G^2+3*G-2*l)*r^2 + 5*G*r*t*s)
      - (4*p*G*r*t*s + (2*p*G^2+2*G)*r^2 + G*r*(r+t*s) - 2*l*r^2) =
    (1-p)*(2*G^2*r^2+4*G*r*t*s) := by
  grind

/-- Square completion multiplied by 4 b λ p², with u = t s. -/
theorem squareCompletion (p G r u l b : R) :
    4*b*l*p^2*(5*G*r*u) - 4*b^2*p^4*u^2 =
    -(2*b*p^2*u-5*G*l*r)^2 + (5*G*l*r)^2 := by
  grind

/-- The radial velocity mismatch is exactly 2. The weight contributes
p² t (t - 4) - ν p² t² and the distance contributes 4q. -/
theorem reflection (p q t ν : R) :
    4*p + 4*(q-p) - 4*p^2*t + (1-ν)*p^2*t^2 =
    4*q + p^2*t*(t-4) - ν*p^2*t^2 := by
  grind

/-- With the first moment converging, the defect in the cost is
(1+B) times the defect in the squared norm. -/
theorem costDefect (B x y a d : R) :
    ((1+B)*x-B*a) - ((1+B)*y-B*d) + B*(a-d) = (1+B)*(x-y) := by
  grind

/-- Coefficient of the radial pairing of the Euler equation,
with x = E|h|² and a = σ² |a_h|². -/
theorem radialPairing (p L B x a : R) :
    p*L*((1+B)*x-B*a) = p*L*(a+(1+B)*(x-a)) := by
  grind

#print axioms coefficient
#print axioms paired
#print axioms drift
#print axioms absorptionRemainder
#print axioms squareCompletion
#print axioms reflection
#print axioms costDefect
#print axioms radialPairing
end SectionThree
