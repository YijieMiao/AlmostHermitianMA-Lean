import Lean

/-!
Scalar calculations from Section 6, independently checked with Lean 4.36.0.
The analytic, spectral and geometric inputs are hypotheses here. See the
companion MAKH v6 table for the corresponding mathematical results.
In identities involving halves the denominators have been cleared.
-/
namespace SectionSix
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- Entries of I, A_v, A_φ and A_w in a fixed frame. -/
theorem affinePath (i v f w t : R) (h : w-i = f-v) :
    v+t*(w-i) = (1-t)*v+t*f := by
  grind

/-- The change of volume form and the difference of the log densities. -/
theorem logDatum (F G b c : R) :
    (F-G+b)+G = F+b ∧ (F+b-G)-(F+c-G) = b-c := by
  grind

/-- The two halves in the local projected Hessian and the complex trace. -/
theorem halfPotential (p H n t : R) (hp : 2*p=H) (ht : t=n+p) :
    2*(t-n)=H := by
  grind

/-- A single coefficient of the coordinate Hessian under a transition map.
A and B contain contractions of the second and first derivatives of T. -/
theorem changeCoordinates (A B p q h k : R) :
    (B*h+A*p)-(B*k+A*q) = B*(h-k)+A*(p-q) := by
  grind

/-- Contraction of the radial Hessian and the drift with exp(-σ|X|²)
factored into e. Here t is the trace and b is the drift paired with X. -/
theorem radialOperator (s a t b e : R) :
    (4*s^2*a-2*s*t)*e-2*s*b*e = s*e*(4*s*a-2*t-2*b) := by
  grind

/-- Matching the inner boundary value of the shifted barrier. -/
theorem innerBoundary (m u d x y : R) (h : d*(x-y)=m-u) :
    u+d*(x-y)=m := by
  grind

/-- Induction step for the difference of two powers.
S is the preceding sum, X and Y stand for the preceding powers. -/
theorem powerDifference (x y S X Y : R) (h : (x-y)*S=X-Y) :
    (x-y)*(x*S+Y)=x*X-y*Y := by
  grind

/-- The local background potential and the unknown both have scale 1/2
in the ddᶜ convention. r, u are the original coefficients. -/
theorem blockiConvention (r u p q : R) (h : 2*p=r) (k : 2*q=u) :
    2*(p+q) = r+u := by
  grind

theorem meanNormalization (m mass : R) (h : mass=1) : m-m*mass=0 := by
  grind

section Ordered
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Comparison at the two contacts allows two different positive densities. -/
theorem contactConstants (a b x y : R) (hx : 0<x) (hy : 0<y)
    (hp : x*a ≤ x*b) (hm : y*b ≤ y*a) : a=b := by
  have h₁ : ¬ b<a := by
    intro h
    have hd : 0<a-b := by grind
    have := OrderedRing.mul_pos hx hd
    grind
  have h₂ : ¬ a<b := by
    intro h
    have hd : 0<b-a := by grind
    have := OrderedRing.mul_pos hy hd
    grind
  grind

/-- The quadratic form of the convex segment satisfies both endpoint bounds. -/
theorem pathWindow (a b l u t : R) (ha : l≤a) (hb : l≤b) (hc : a≤u)
    (hd : b≤u) (ht : 0≤t) (ht' : t≤1) :
    l ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ u := by
  have hk : 0≤1-t := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left ha hk
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hb ht
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hc hk
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hd ht
  grind

/-- The trace comparison uses the projected rank-one trace, not its real double. -/
theorem symbolBounds (k K q trp z : R) (h : 2*trp=q)
    (hl : k*trp≤z) (hu : z≤K*trp) :
    k*q≤2*z ∧ 2*z≤K*q := by
  rw [← h]
  grind

/-- Preservation of a strictly positive lower bound as the error tends to zero. -/
theorem limitWindow (l u x : R)
    (hc : ∀ e : R, 0<e → ∃ y : R, l≤y ∧ y≤u ∧ x-y<e ∧ y-x<e) :
    l≤x ∧ x≤u := by
  constructor
  · apply Classical.byContradiction
    intro h
    obtain ⟨y, hy⟩ := hc (l-x) (by grind)
    grind
  · apply Classical.byContradiction
    intro h
    obtain ⟨y, hy⟩ := hc (x-u) (by grind)
    grind

/-- Transfer at a fixed point pair. d is the fixed distance to the exponent α. -/
theorem holderPair (C d z : R)
    (hc : ∀ e : R, 0<e → ∃ w : R, w≤C*d ∧ z-w<e) : z≤C*d := by
  apply Classical.byContradiction
  intro h
  obtain ⟨w, hw⟩ := hc (z-C*d) (by grind)
  grind

theorem supportingPlane (a b L : R) (h : a≤b) (hs : b-a≤L) : 0≤L := by
  grind

/-- x stands for |X|², r stands for R², and D is R times the drift bound. -/
theorem annularGap (s l x r a b t T D : R) (hs : 0≤s) (hl : 0≤l)
    (hx : r≤4*x) (ha : l*x≤a) (hb : b≤D) (ht : t≤T)
    (hchoice : s*l*r=1+2*T+2*D) : 1≤4*s*a-2*t-2*b := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hx hl
  have h₂ : l*r≤4*a := by grind
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left h₂ hs
  grind

theorem outsideSphere (w m d x y : R) (hw : w≤m) (hd : 0≤d) (h : x≤y) :
    w+d*(x-y)≤m := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h hd
  grind

/-- Both contact cases give the same strictly negative test. -/
theorem strictContact (d s e gap : R) (hd : 0<d) (hs : 0<s)
    (he : 0<e) (hg : 0<gap) : -d*(s*e*gap)<0 := by
  have := OrderedRing.mul_pos hd (OrderedRing.mul_pos (OrderedRing.mul_pos hs he) hg)
  grind

theorem massFactor (V u : R) (hv : 0<V) (h : V=u*V) : u=1 := by
  exact contactConstants u 1 V V hv hv (by grind) (by grind)

theorem meanNorm (f g m C : R) (hf : f≤C) (hm : m≤f) (hg : g≤f+m) :
    g≤2*C := by
  grind

end Ordered
#print axioms affinePath
#print axioms logDatum
#print axioms halfPotential
#print axioms changeCoordinates
#print axioms radialOperator
#print axioms innerBoundary
#print axioms powerDifference
#print axioms blockiConvention
#print axioms meanNormalization
#print axioms contactConstants
#print axioms pathWindow
#print axioms symbolBounds
#print axioms limitWindow
#print axioms holderPair
#print axioms supportingPlane
#print axioms annularGap
#print axioms outsideSphere
#print axioms strictContact
#print axioms massFactor
#print axioms meanNorm
end SectionSix
