module
import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH MAKH.TwoPoint Bundle Manifold TauCeti.Manifold Set Filter Topology MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace ComplexOrder MatrixOrder Real
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

section

variable {X : Type*} [MetricSpace X] {φ W : X → ℝ} {ψ : ℝ → ℝ} {x y : X} {L S : ℝ}

example (hw : ∀ t, 0 < W t) (hs : 0 < S) (h₀ : ψ 0 = 0)
    (hψ : ∀ r ∈ Ioc 0 S, 0 < ψ r) :
    L ∈ upperBounds (quotients φ W (cutoff ψ S)) ↔
      ∀ z, score φ W ψ L S z ≤ 0 :=
  MAKH.TwoPoint.slope_bound_iff hw hs h₀ hψ

example (hw : ∀ t, 0 < W t) (hs : 0 < S) (h₀ : ψ 0 = 0)
    (hψ : ∀ r ∈ Ioc 0 S, 0 < ψ r) (hxy : x ≠ y) :
    IsGreatest (quotients φ W (cutoff ψ S)) L ∧ quotient φ W (cutoff ψ S) x y = L ↔
      IsMaxOn (score φ W ψ L S) univ (x,y) ∧ score φ W ψ L S (x,y) = 0 :=
  MAKH.TwoPoint.contact_iff hw hs h₀ hψ hxy

example {Ψ : ℝ → ℝ} (hw : ∀ t, 0 < W t)
    (hΨ : ∀ r, 0 < r → 0 < Ψ r) (he : ∀ r ∈ Ioo 0 S, Ψ r = ψ r)
    (hd : dist x y ∈ Ioo 0 S) (hm : IsGreatest (quotients φ W Ψ) L)
    (hxy : quotient φ W Ψ x y = L) :
    φ y - φ x = L * W x * ψ (dist x y) ∧
      score φ W ψ L S (x,y) = 0 ∧ IsLocalMax (score φ W ψ L S) (x,y) :=
  MAKH.TwoPoint.quotient_contact hw hΨ he hd hm hxy

example [CompactSpace X] (hφ : Continuous φ) (hW : Continuous W)
    (hw : ∀ t, 0 < W t) (hψ : ContinuousOn ψ (Ioi 0)) (hp : ∀ r, 0 < r → 0 < ψ r)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, C < t → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a b, dist a b = r →
      quotient φ W ψ a b ≤ t)
    (ht : ∃ a b, a ≠ b ∧ C < quotient φ W ψ a b) :
    let L := optimalSlope φ W ψ
    0 < L ∧ C < L ∧ IsGreatest (quotients φ W ψ) L ∧
      ∃ x y, x ≠ y ∧ quotient φ W ψ x y = L :=
  MAKH.TwoPoint.off_diagonal hφ hW hw hψ hp hC hd ht

end

example {S : ℝ} {θ : ℝ → ℝ} (hS : 0 < S)
    (hc : ContinuousOn θ (Ioi 0)) (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 S))
    (hθ : ∀ r ∈ Ioo 0 S, θ r ≤ 1) :
    let Ψ := cutoff (gaugePsi θ 1) S
    ContinuousOn Ψ (Ici 0) ∧ MonotoneOn Ψ (Ici 0) ∧ Ψ 0 = 0 ∧
      (∀ r, 0 < r → 0 < Ψ r) ∧ ∀ r ∈ Ioo 0 S, Ψ r = gaugePsi θ 1 r :=
  MAKH.TwoPoint.cutoff_gauge hS hc hi hθ

example {X : Type*} [MetricSpace X] {φ W : ℕ → X → ℝ}
    {Ψ η : ℝ → ℝ} {m C : ℝ} (hm : 0 < m)
    (hw : ∀ i x, m ≤ W i x)
    (hC : ∀ i x y, φ i y - φ i x ≤ C)
    (hc : ∀ i x y, φ i y - φ i x ≤ η (dist x y))
    (hη : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hΨ : MonotoneOn Ψ (Ici 0)) (hp : ∀ r, 0 < r → 0 < Ψ r)
    {x y : ℕ → X} (hxy : ∀ i, x i ≠ y i)
    (he : ∀ i, quotient (φ i) (W i) Ψ (x i) (y i) = optimalSlope (φ i) (W i) Ψ)
    (hL : Tendsto (fun i => optimalSlope (φ i) (W i) Ψ) atTop atTop) :
    Tendsto (fun i => dist (x i) (y i)) atTop (𝓝[>] 0) ∧
      Tendsto (fun i => φ i (y i)-φ i (x i)) atTop (𝓝 0) :=
  MAKH.TwoPoint.shrinking hm hw hC hc hη hΨ hp hxy he hL

section

variable {X : Type*} [MetricSpace X] {n : ℕ}
  {ψ Ψ Z η : ℝ → ℝ} {K C R S d m a : ℝ}

example (hK : 0 ≤ K) (hR : 0 < R) (hS : 0 < S)
    (hd : 0 < d) (hm : 0 < m) (ha : 0 ≤ a) (C : ℝ)
    (hΨ : MonotoneOn Ψ (Ici 0)) (hp : ∀ r, 0 < r → 0 < Ψ r) (h₀ : Ψ 0 = 0)
    (hlo : ∀ r ∈ Ioo 0 S, d*r ≤ Ψ r)
    (hsmall : SmallScale Z η (P ψ) (Q ψ) n (2*K+2) a) :
    ∃ L : ℝ, 0 < L ∧ ∀ (φ W : X → ℝ),
    (∀ x, m ≤ W x ∧ W x ≤ 1) → (∀ x y, φ y - φ x ≤ C) →
    (∀ x y, dist x y < R → φ y - φ x ≤ η (dist x y)) →
    let l := optimalSlope φ W Ψ
    0 < l → IsGreatest (quotients φ W Ψ) l →
    (∀ x y, x ≠ y → quotient φ W Ψ x y = l →
      let r := dist x y
      let D := φ y - φ x
      let p := P ψ r
      let q := Q ψ r
      r < R → r < S → 1/3 ≤ p → p ≤ 1 → p+q-p^2 ≤ 0 →
      r^2 ≤ D → (K^2+3*K)*r^2 ≤ -2*q →
      Z r+(n+2:ℝ)*(a*D) ≤ 1/2 →
      |q|/endpointCap K ≤ 2*(Z r+(n+2:ℝ)*(a*D))) →
    l ≤ L ∧ ∀ x y, |φ x - φ y| ≤ L * Ψ (dist x y) :=
  MAKH.TwoPoint.quotient_ceiling (X:=X) hK hR hS hd hm ha C hΨ hp h₀ hlo hsmall

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "M" => Matrix ι ι ℂ
variable {A B : Matrix ι ι ℂ} {i : ι} {w K r p q t b l c E : ℝ}
example {N B : Matrix ι ι ℂ} (hN : N.PosDef) (hNB : N ≤ B) :
    B ≤ (B.det.re / N.det.re) • N :=
  MAKH.TwoPoint.det_ratio_order hN hNB

example (h : SharpContact i A B K r p q t b l c w) :
    Contact i A B K r p q t b l c w :=
  MAKH.TwoPoint.SharpContact.basic h

example
    (ht : 0 ≤ t) (ht' : t < 1) (hp' : p ≤ 1)
    (hl : 0 < l) (hb : 0 ≤ b) (hw : 0 < w) (hc : 1 ≤ c)
    (h : SharpContact i A B K r p q t b l c w) :
    2*w*val B (radial i) - c*(2*w*val A (radial i)) ≤ 4*q+(K^2+3*K)*r^2 :=
  MAKH.TwoPoint.SharpContact.reflect ht ht' hp' hl hb hw hc h

example (hA : A.PosDef) (hB : B.PosDef) (hK : 0 ≤ K)
    (hr : 0 < r) (hp : 1/3 ≤ p) (hp' : p ≤ 1)
    (hq : p+q-p^2 ≤ 0) (hl : threshold K ≤ l) (hb : 9*(5*K)^2 ≤ b)
    (hw : 0 < w) (hc : (c-1)*w=l*r^2)
    (ht : 1-t=c⁻¹) (h : SharpContact i A B K r p q t b l c w) :
    let N := star (contraction i t) * B * contraction i t
    let C := c • A
    1 ≤ c ∧ 0 ≤ t ∧ t < 1 ∧ N.PosDef ∧ N ≤ C ∧
    2*w*val B (radial i) - c*(2*w*val A (radial i)) ≤ 4*q+(K^2+3*K)*r^2 ∧
    C.det.re / N.det.re = c^(Fintype.card ι + 2) * A.det.re / B.det.re :=
  MAKH.TwoPoint.SharpContact.order hA hB hK hr hp hp' hq hl hb hw hc ht h

example (hA : A.PosDef) (hB : B.PosDef) (hK : 0 ≤ K)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : 1/3 ≤ p) (hp' : p ≤ 1)
    (hq : p+q-p^2 ≤ 0) (hl : threshold K ≤ l) (hb : 9*(5*K)^2 ≤ b)
    (hw : 0 < w) (hw' : w ≤ 1) (hc : (c-1)*w=l*r^2)
    (ht : 1-t=c⁻¹) (h : SharpContact i A B K r p q t b l c w)
    (hs : (K^2+3*K)*r^2 ≤ -2*q)
    (hlog : Real.log A.det.re - Real.log B.det.re +
      (Fintype.card ι + 2 : ℝ) * Real.log c ≤ E) (hE : 0 ≤ E) (hE' : E ≤ 1/2) :
    let N := star (contraction i t) * B * contraction i t
    let C := c • A
    let R := C.det.re / N.det.re
    N.PosDef ∧ N ≤ C ∧
    2*w*val B (radial i) - c*(2*w*val A (radial i)) ≤ 4*q+(K^2+3*K)*r^2 ∧
    |q| ≤ w*(val C (radial i) - val N (radial i)) ∧
    (∀ Y : V, ‖Y‖ = 1 → w*val B Y ≤ endpointCap K) ∧
    R = c^(Fintype.card ι + 2) * A.det.re / B.det.re ∧
    1+|q|/endpointCap K ≤ R ∧ R ≤ 1+2*E :=
  MAKH.TwoPoint.SharpContact.comparison hA hB hK hr hr' hp hp' hq hl hb hw hw' hc ht h hs hlog hE hE'

end

section
open MAKH.AH MAKH.Intrinsic MAKH.GeoPath Module Metric
variable {K A r l D b p q : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin n)

example (hj : IsComplexField j) {hw : IsPositiveForm j ωg}
    {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ}
    (hs : solution n hw hχ φ F b₀) (hf : HasDensity hw n φ f)
    {x y : M} {ex ey : Frame n E} (hx : ex.adapted j ωg x) (hy : ey.adapted j ωg y)
    {i : Fin n} (hr : 0 < r) (hD : 0 < D) (hl : 0 < l)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : 0 ≤ A) (hK : 8*A ≤ K)
    (hZ : ∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      (ey.Z j y Y i).re - (ex.Z j x X i).re ≤ K*(r+‖Y-X‖))
    (hv : ∀ X Y : V, let d := (Y i).re - (X i).re
      ey.D φ y Y - (1+l*D)*ex.D φ x X = p*D/r*d ∧
      (‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ∃ s : ℝ, 0 ≤ s ∧ s ≤ ‖Y-X‖+K*r ∧ s ≤ 2 ∧
        ey.H φ y Y - (1+l*D)*ex.H φ x X ≤ D/r^2 * (p*s^2+(q-p)*d^2+
          2*p*l*r*ex.D φ x X*d+(l^2-b*l)*r^2*(ex.D φ x X)^2)+
          4*p*A*D*(‖X‖^2+‖Y‖^2))) :
    ∃ U W : Matrix (Fin n) (Fin n) ℂ, U.PosDef ∧ W.PosDef ∧
      U.det.re = f x ∧ W.det.re = f y ∧
      (∀ X, 2*val U X = 2*‖X‖^2 + ex.H φ x X + ex.H φ x (J X) + ex.D φ x (ex.Z j x X)) ∧
      (∀ Y, 2*val W Y = 2*‖Y‖^2 + ey.H φ y Y + ey.H φ y (J Y) + ey.D φ y (ey.Z j y Y)) ∧
      SharpContact i U W K r p q (1-(1+l*D)⁻¹) b l (1+l*D) (r^2/D) :=
  MAKH.TwoPoint.sharp_variation hj hs hf hx hy hr hD hl hp hp' hA hK hZ hv

end

section
open MAKH.AH MAKH.Intrinsic MAKH.GeoPath Module Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
open Manifold TauCeti.Manifold MAKH.GeoPath
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M]
example [Nonempty M] {φ W : M → ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W) (hw : ∀ x, 0 < W x) :
    ∃ A C δ : ℝ, 0 ≤ A ∧ 0 < C ∧ 0 < δ ∧
      IsGreatest (Set.range (fun x => ‖mvfderiv I₀ φ x‖ / W x)) A ∧
      (∀ x y, dist x y < δ →
        (φ y - φ x)/W x ≤ (A+C*dist x y)*dist x y) ∧
      (0 < A → ∀ r ∈ Ioo 0 δ, ∃ x y, dist x y = r ∧
        (A-C*r)*r ≤ (φ y-φ x)/W x) :=
  MAKH.TwoPoint.diagonal_bound hφ hW hw

variable {φ W : M → ℝ}
example (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W) (hw : ∀ x, 0 < W x) (hn : ∃ x y, φ x ≠ φ y) :
    let L := optimalSlope φ W Real.sqrt
    0 < L ∧ IsGreatest (quotients φ W Real.sqrt) L ∧
    ∃ x y, x ≠ y ∧ quotient φ W Real.sqrt x y = L :=
  MAKH.TwoPoint.sqrt_maximum hφ hW hw hn

example {Ψ θ : ℝ → ℝ} {S c : ℝ}
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I₀ 𝓘(ℝ) ∞ W) (hw : ∀ x, 0 < W x) (hn : ∃ x y, φ x ≠ φ y)
    (hS : 0 < S) (hc : 0 < c) (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 S))
    (hgain : ∀ᶠ t in 𝓝[>] 0, c * √t ≤ gaugeI θ t)
    (hΨ : ContinuousOn Ψ (Ioi 0)) (hp : ∀ r, 0 < r → 0 < Ψ r)
    (he : ∀ r ∈ Ioo 0 S, Ψ r = gaugePsi θ 1 r) :
    let L := optimalSlope φ W Ψ
    0 < L ∧ IsGreatest (quotients φ W Ψ) L ∧
    (∃ x y, x ≠ y ∧ quotient φ W Ψ x y = L) ∧
    ∃ A : ℝ, IsGreatest (Set.range (fun x => ‖mvfderiv I₀ φ x‖ / W x)) A ∧ A < L ∧
      ∀ t, A < t → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a b, dist a b = r → quotient φ W Ψ a b ≤ t :=
  MAKH.TwoPoint.gauge_maximum hφ hW hw hn hS hc hi hgain hΨ hp he

example :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧
    ∀ {K S : ℝ} {φ : M → ℝ} {Ψ ψ : ℝ → ℝ} {x y : M},
    0 ≤ K → ContMDiff I₀ 𝓘(ℝ) 2 φ →
    (∀ r, 0 < r → 0 < Ψ r) → (∀ r ∈ Ioo 0 S, Ψ r = ψ r) →
    let L := optimalSlope φ (weight K φ) Ψ
    let r := dist x y
    let D := φ y - φ x
    let l := rate K (φ x)
    let c := 1+l*D
    let p := P ψ r
    let q := Q ψ r
    let h := p*D/r
    0 < L → IsGreatest (quotients φ (weight K φ) Ψ) L →
    quotient φ (weight K φ) Ψ x y = L → 0 < r → r < R → r < S →
    ContDiffAt ℝ 2 ψ r → 0 ≤ p → p ≤ 1 →
    D = L*weight K φ x*ψ r ∧ 0 < D ∧
    ∃ (U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ y) (e : TangentSpace I₀ x),
      ‖e‖ = 1 ∧
      (∃ (ρ : ℝ) (P₀ : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ ρ x y t)),
        r < ρ ∧ (∀ p : M, IsNormalDomain I₀ M p (ball 0 ρ)) ∧
        Transport (x:=x) (I:=I₀) (segment I₀ ρ x y) P₀ ∧
        (∀ Z, P₀ 0 Z = Z) ∧ (∀ Z, P₀ 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, P₀ t (r • e) = curveVelocity I₀ (segment I₀ ρ x y) t) ∧
      (∀ X, mvfderiv I₀ φ x X = h/c * ⟪e,X⟫) ∧
      (∀ Y, mvfderiv I₀ φ y Y = h * ⟪U e,Y⟫) ∧
      ∀ X Y, let δ := ⟪U e,Y⟫ - ⟪e,X⟫
             let dx := mvfderiv I₀ φ x X
             hessian I₀ φ y Y Y - c * hessian I₀ φ x X X ≤
               D / r^2 * (p * ‖U.symm Y-X‖^2 + (q-p) * δ^2 +
                2*p*l*r * dx * δ + (l^2-strength K*l) * r^2 * dx^2) +
                A*D * (‖X‖^2 + ‖Y‖^2) :=
  MAKH.TwoPoint.quotient_variation (E:=E) (M:=M)

example (hdim : finrank ℝ E = 2*n) (hj : IsComplexField j)
    (hw : IsPositiveForm j ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ R ≤ 1 ∧
    ∀ {χ : TwoField E M} {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ},
    solution n hw hχ φ F b₀ → HasDensity hw n φ f →
    ∀ {S : ℝ} {Ψ ψ : ℝ → ℝ} {x y : M},
    (∀ r, 0 < r → 0 < Ψ r) → (∀ r ∈ Ioo 0 S, Ψ r = ψ r) →
    let L := optimalSlope φ (weight K φ) Ψ
    let r := dist x y
    let D := φ y - φ x
    let l := rate K (φ x)
    let c := 1+l*D
    let p := P ψ r
    let q := Q ψ r
    0 < L → IsGreatest (quotients φ (weight K φ) Ψ) L →
    quotient φ (weight K φ) Ψ x y = L → 0 < r → r < R → r < S →
    ContDiffAt ℝ 2 ψ r → 0 ≤ p → p ≤ 1 →
    D = L*weight K φ x*ψ r ∧ 0 < D ∧
    ∃ (ex ey : Frame n E) (U W : Matrix (Fin n) (Fin n) ℂ),
      ex.adapted j ωg x ∧ ey.adapted j ωg y ∧
      ex.Γ = chartGamma E x ∧ ey.Γ = chartGamma E y ∧
      U.PosDef ∧ W.PosDef ∧ U.det.re = f x ∧ W.det.re = f y ∧
      (∀ X, 2*val U X = 2*‖X‖^2 + ex.H φ x X + ex.H φ x (J X) + ex.D φ x (ex.Z j x X)) ∧
      (∀ Y, 2*val W Y = 2*‖Y‖^2 + ey.H φ y Y + ey.H φ y (J Y) + ey.D φ y (ey.Z j y Y)) ∧
      SharpContact i U W K r p q (1-c⁻¹) (strength K) l c (r^2/D) :=
  MAKH.TwoPoint.quotient_frames hdim hj hw hg i

example (hdim : finrank ℝ E = 2*n) (hj : IsComplexField j)
    (hw : IsPositiveForm j ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) :
    ∃ K R : ℝ, 0 ≤ K ∧ 0 < R ∧ R ≤ 1 ∧
    ∀ {χ : TwoField E M} {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ},
    solution n hw hχ φ F b₀ → HasDensity hw n φ f →
    ∀ {S C Z : ℝ} {Ψ ψ : ℝ → ℝ} {x y : M},
    (∀ r, 0 < r → 0 < Ψ r) → (∀ r ∈ Ioo 0 S, Ψ r = ψ r) →
    let L := optimalSlope φ (weight K φ) Ψ
    let r := dist x y
    let D := φ y - φ x
    let l := rate K (φ x)
    let c := 1+l*D
    let p := P ψ r
    let q := Q ψ r
    0 < L → IsGreatest (quotients φ (weight K φ) Ψ) L →
    quotient φ (weight K φ) Ψ x y = L → 0 < r → r < R → r < S →
    ContDiffAt ℝ 2 ψ r → 1/3 ≤ p → p ≤ 1 → p+q-p^2 ≤ 0 →
    -C ≤ φ x → φ x ≤ 0 → Real.log (f x) - Real.log (f y) ≤ Z →
    r^2 ≤ D → (K^2+3*K)*r^2 ≤ -2*q → 0 ≤ Z →
    let Z' := Z+(n+2:ℝ)*(upper K C*D)
    Z' ≤ 1/2 →
    1+|q|/endpointCap K ≤ c^(n+2)*f x/f y ∧ c^(n+2)*f x/f y ≤ 1+2*Z' ∧
    D = L*weight K φ x*ψ r ∧ 0 < D ∧
    ∃ (ex ey : Frame n E) (U W : Matrix (Fin n) (Fin n) ℂ),
      ex.adapted j ωg x ∧ ey.adapted j ωg y ∧
      ex.Γ = chartGamma E x ∧ ey.Γ = chartGamma E y ∧
      U.PosDef ∧ W.PosDef ∧ U.det.re = f x ∧ W.det.re = f y ∧
      (∀ X, 2*val U X = 2*‖X‖^2 + ex.H φ x X + ex.H φ x (J X) + ex.D φ x (ex.Z j x X)) ∧
      (∀ Y, 2*val W Y = 2*‖Y‖^2 + ey.H φ y Y + ey.H φ y (J Y) + ey.D φ y (ey.Z j y Y)) ∧
      let t := l*D/c
      let N := star (contraction i t) * W * contraction i t
      let A := c • U
      N.PosDef ∧ N ≤ A ∧
      2*val W (radial i) - 2*c*val U (radial i) ≤ (4*q+(K^2+3*K)*r^2)*(D/r^2) ∧
      |q| *(D/r^2) ≤ val A (radial i)-val N (radial i) ∧
      (∀ Y : V, ‖Y‖ = 1 → val W Y ≤ endpointCap K*(D/r^2)) ∧
      A.det.re/N.det.re = c^(n+2)*f x/f y :=
  MAKH.TwoPoint.quotient_comparison hdim hj hw hg i

example (hdim : finrank ℝ E = 2*n) (hj : IsComplexField j)
    (hw : IsPositiveForm j ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (i : Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {S R d C : ℝ} {Ψ ψ Z η : ℝ → ℝ},
    0 < R → 0 < S → 0 < d →
    MonotoneOn Ψ (Ici 0) → (∀ r, 0 < r → 0 < Ψ r) → Ψ 0 = 0 →
    (∀ r ∈ Ioo 0 S, Ψ r = ψ r) → (∀ r ∈ Ioo 0 S, d*r ≤ Ψ r) →
    (∀ r ∈ Ioo 0 S, ContDiffAt ℝ 2 ψ r) → (∀ r ∈ Ioo 0 R, 0 ≤ Z r) →
    SmallScale Z η (P ψ) (Q ψ) n (2*K+2) (upper K C) →
    ∃ H : ℝ, 0 < H ∧
    ∀ {χ : TwoField E M} {hχ : IsPositiveForm j χ} {φ F f : M → ℝ} {b₀ : ℝ},
    solution n hw hχ φ F b₀ → HasDensity hw n φ f →
    (∀ x, -C ≤ φ x ∧ φ x ≤ 0) →
    (∀ x y, dist x y < R → Real.log (f x)-Real.log (f y) ≤ Z (dist x y)) →
    (∀ x y, dist x y < R → φ y-φ x ≤ η (dist x y)) →
    let L := optimalSlope φ (weight K φ) Ψ
    0 < L → IsGreatest (quotients φ (weight K φ) Ψ) L →
    L ≤ H ∧ ∀ x y, |φ x-φ y| ≤ H*Ψ (dist x y) :=
  MAKH.TwoPoint.quotient_round hdim hj hw hg i

example [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (A : ℝ) :
    (∃ H : ℝ, 0 < H ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x y, |φ x - φ y| ≤ H * √(dist x y)) ∧
    (DiniAt Ω R 1 → ∃ G : ℝ, 0 < G ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x y, |φ x - φ y| ≤ G * dist x y) ∧
        ∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) :=
  MAKH.TwoPoint.quotient_estimates hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ A

end

assert_no_sorry MAKH.TwoPoint.quotient_ceiling
#print axioms MAKH.TwoPoint.quotient_ceiling
assert_no_sorry MAKH.TwoPoint.quotient_variation
#print axioms MAKH.TwoPoint.quotient_variation
assert_no_sorry MAKH.TwoPoint.quotient
#print axioms MAKH.TwoPoint.quotient
assert_no_sorry MAKH.TwoPoint.quotients
#print axioms MAKH.TwoPoint.quotients
assert_no_sorry MAKH.TwoPoint.optimalSlope
#print axioms MAKH.TwoPoint.optimalSlope
assert_no_sorry MAKH.TwoPoint.cutoff
#print axioms MAKH.TwoPoint.cutoff
assert_no_sorry MAKH.TwoPoint.slope_bound_iff
#print axioms MAKH.TwoPoint.slope_bound_iff
assert_no_sorry MAKH.TwoPoint.contact_iff
#print axioms MAKH.TwoPoint.contact_iff
assert_no_sorry MAKH.TwoPoint.quotient_contact
#print axioms MAKH.TwoPoint.quotient_contact
assert_no_sorry MAKH.TwoPoint.off_diagonal
#print axioms MAKH.TwoPoint.off_diagonal
assert_no_sorry MAKH.TwoPoint.quotient_frames
#print axioms MAKH.TwoPoint.quotient_frames
assert_no_sorry MAKH.TwoPoint.sharp_variation
#print axioms MAKH.TwoPoint.sharp_variation
assert_no_sorry MAKH.TwoPoint.sqrt_maximum
#print axioms MAKH.TwoPoint.sqrt_maximum
assert_no_sorry MAKH.TwoPoint.gauge_maximum
#print axioms MAKH.TwoPoint.gauge_maximum
assert_no_sorry MAKH.TwoPoint.SharpContact.order
#print axioms MAKH.TwoPoint.SharpContact.order
assert_no_sorry MAKH.TwoPoint.SharpContact.comparison
#print axioms MAKH.TwoPoint.SharpContact.comparison
assert_no_sorry MAKH.TwoPoint.det_ratio_order
#print axioms MAKH.TwoPoint.det_ratio_order
assert_no_sorry MAKH.TwoPoint.SharpContact
#print axioms MAKH.TwoPoint.SharpContact
assert_no_sorry MAKH.TwoPoint.SharpContact.basic
#print axioms MAKH.TwoPoint.SharpContact.basic
assert_no_sorry MAKH.TwoPoint.SharpContact.reflect
#print axioms MAKH.TwoPoint.SharpContact.reflect
assert_no_sorry MAKH.TwoPoint.quotient_comparison
#print axioms MAKH.TwoPoint.quotient_comparison
assert_no_sorry MAKH.TwoPoint.quotient_round
#print axioms MAKH.TwoPoint.quotient_round
assert_no_sorry MAKH.TwoPoint.quotient_estimates
#print axioms MAKH.TwoPoint.quotient_estimates
assert_no_sorry MAKH.TwoPoint.cutoff_gauge
#print axioms MAKH.TwoPoint.cutoff_gauge
assert_no_sorry MAKH.TwoPoint.shrinking
#print axioms MAKH.TwoPoint.shrinking
assert_no_sorry MAKH.TwoPoint.diagonal_bound
#print axioms MAKH.TwoPoint.diagonal_bound

example {p q t b l D c x y s : ℝ}
    (hl : 0 < l) (hc : 0 < c) (ht : t = l*D/c) (hs : x^2+y^2 = s^2)
    (K r : ℝ) :
    (p+q)*t^2 - 2*p^2*t^2 + p^2*(l^2-b*l)*D^2/c^2 =
      (p+q-p^2)*t^2 - b*l*p^2*D^2/c^2 ∧
    cost K r p q t b l x (-t*x) (t*s) + cost K r p q t b l y (-t*y) (t*s) =
      ((p+q-p^2)*t^2 - b*l*p^2*D^2/c^2)*s^2 +
        4*p*t*s*K*r + 2*p*K^2*r^2 + 2*K*r^2 :=
  MAKH.TwoPoint.contraction_coefficient hl hc ht hs K r
assert_no_sorry MAKH.TwoPoint.contraction_coefficient
#print axioms MAKH.TwoPoint.contraction_coefficient

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [PreconnectedSpace M] {φ W : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ)
    (hw : ∀ x, 0 < W x) (hn : ∃ x y, φ x ≠ φ y)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {A : ℝ}
    (ha : IsGreatest (Set.range (fun x => ‖mvfderiv 𝓘(ℝ,E) φ x‖ / W x)) A) :
    0 < A :=
  MAKH.TwoPoint.diagonal_positive hφ hw hn ha
assert_no_sorry MAKH.TwoPoint.diagonal_positive
#print axioms MAKH.TwoPoint.diagonal_positive
