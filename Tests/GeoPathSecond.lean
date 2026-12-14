module
import MAKH

open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH MAKH.GeoPath
open scoped ContDiff Manifold Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

example {r : ℝ} (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {x y : M} (hxy : dist x y < r) (hne : x ≠ y)
    (X : TangentSpace I x) (Y : TangentSpace I y) :
    let a := maximalGeodesic I M x X
    let b := maximalGeodesic I M y Y
    let F := fun q ↦ segment I r (a q) (b q)
    let V := fun t ↦ curveVelocity I (fun q ↦ F q t) 0
    let d := fun q ↦ dist (a q) (b q)
    (∀ᶠ q in 𝓝 (0:ℝ), F q 0 = a q ∧ F q 1 = b q ∧
      pathELength I (F q) 0 1 = edist (a q) (b q)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z : ℝ × ℝ ↦ F z.1 z.2) (0,t)) ∧
    (∃ S : Set ℝ, IsOpen S ∧ Icc (0:ℝ) 1 ⊆ S ∧ IsJacobiFieldOn I (F 0) V S) ∧
    HasDerivAt d ((pairing I F 0 1 - pairing I F 0 0) / dist x y) 0 ∧
    HasDerivAt (deriv d) ((indexForm I (F 0) V V 0 1 - deriv d 0 ^ 2) / dist x y) 0 :=
  moving_endpoints hn hxy hne X Y

example {x : M} {X : TangentSpace I x} {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) :
    deriv (φ ∘ maximalGeodesic I M x X) 0 = mvfderiv I φ x X ∧
    deriv (deriv (φ ∘ maximalGeodesic I M x X)) 0 = hessian I φ x X X :=
  along_geodesic hφ X

example [CompactSpace M] :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ CurvatureBound I M K ∧
      ∀ x y : M, 0 < dist x y → dist x y < R →
      ∃ (U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y) (e : TangentSpace I x),
      ‖e‖ = 1 ∧
      (∃ (r : ℝ) (P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (segment I r x y t)),
        dist x y < r ∧ (∀ p : M, IsNormalDomain I M p (ball 0 r)) ∧
        Transport (x:=x) (I:=I) (segment I r x y) P ∧
        (∀ Z, P 0 Z = Z) ∧ (∀ Z, P 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I (segment I r x y) t) ∧
      ∀ (φ : M → ℝ) (Φ ψ : ℝ → ℝ) {L S b p q l D : ℝ}
        (_hφ : ContMDiff I 𝓘(ℝ) 2 φ)
        (_hS : dist x y < S) (_hL : 0 ≤ L)
        (_hΦ : ContDiffAt ℝ 2 Φ (φ x)) (_hψ : ContDiffAt ℝ 2 ψ (dist x y))
        (_hl : l = deriv Φ (φ x)) (_hb : deriv (deriv Φ) (φ x) = -b * l)
        (_hp : p = dist x y * deriv ψ (dist x y) / ψ (dist x y))
        (_hq : q = (dist x y)^2 * deriv (deriv ψ) (dist x y) / ψ (dist x y))
        (_hp' : 0 ≤ p) (_hψpos : 0 < ψ (dist x y))
        (_hD : D = L * Real.exp (Φ (φ x)) * ψ (dist x y))
        (_hmax : IsLocalMax (TwoPoint.score φ (fun z ↦ Real.exp (Φ (φ z))) ψ L S) (x,y))
        (X Y : TangentSpace I x),
        let u := φ ∘ maximalGeodesic I M x X
        let v := φ ∘ maximalGeodesic I M y (U Y)
        let δ := inner ℝ e Y - inner ℝ e X
        let d := dist x y
        deriv v 0 - (1 + l * D) * deriv u 0 = p * D / d * δ ∧
        deriv (deriv v) 0 - (1 + l * D) * deriv (deriv u) 0 ≤
          D / d^2 * (p * ‖Y-X‖^2 + (q-p) * δ^2 +
            2*p*l*d * deriv u 0 * δ + (l^2-b*l) * d^2 * (deriv u 0)^2) +
            4*p*K*D * (‖X‖^2 + ‖Y‖^2) :=
  uniform_cost
