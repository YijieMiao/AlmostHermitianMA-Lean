module

public import MAKH.GeoPathHessian
public import MAKH.GeoPathCost
public import MAKH.LeviPullback
public import MAKH.Normalization

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)


/-- The chart connection is determined by the actual bundle metric. -/
def chartGamma (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (x : M) : E →L[ℝ] E →L[ℝ] E :=
  Chart.christoffel (Riemannian.chartMetric x) (chartAt E x x)

theorem chartGamma_symm (x : M) (X Y : E) :
    chartGamma E x X Y = chartGamma E x Y X :=
  (Riemannian.chartMetric_isChartMetric x).christoffel_symm (mem_extChartAt_target x) X Y

theorem chart_jet {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) {x : M}
    (X : TangentSpace I₀ x) :
    deriv (φ ∘ maximalGeodesic I₀ M x X) 0 =
      fderiv ℝ (localPotential E φ x) (chartAt E x x) X ∧
    deriv (deriv (φ ∘ maximalGeodesic I₀ M x X)) 0 =
      Chart.realHessian (chartGamma E x) (localPotential E φ x) (chartAt E x x) X X := by
  obtain ⟨h₁,h₂⟩ := along_geodesic hφ X
  let V : ∀ y : M, TangentSpace I₀ y := FiberBundle.extend E X
  have hV : ContMDiffAt I₀ (I₀).tangent 1
      (fun y ↦ TotalSpace.mk' E y (V y)) x := FiberBundle.contMDiffAt_extend I₀ E X
  have hd := hV.mdifferentiableAt one_ne_zero
  have he := hessian_apply_eq_mvfderiv_sub x hφ.contMDiffAt V V hd
  have hm := Riemannian.leviHessian_chartMetric (X:=V) (Y:=V) hφ.contMDiffAt hd hV
  have hh := he.trans hm
  unfold V at hh
  rw [FiberBundle.extend_apply_self] at hh
  exact ⟨h₁.trans (Riemannian.scalar_derivative_coordinates
    (hφ.contMDiffAt.mdifferentiableAt (by norm_num)) X), h₂.trans hh⟩


variable [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- Chart form of the intrinsic moving-endpoint estimate. The Hessian
correction uses the coordinate Christoffel symbols of this very metric. -/
theorem uniform_contact [CompactSpace M] :
    ∃ K R : ℝ, 0 < K ∧ 0 < R ∧ CurvatureBound I₀ M K ∧
      ∀ x y : M, 0 < dist x y → dist x y < R →
      ∃ (U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ y) (e : TangentSpace I₀ x),
      ‖e‖ = 1 ∧
      (∃ (r : ℝ) (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)),
        dist x y < r ∧ (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) ∧
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P ∧
        (∀ Z, P 0 Z = Z) ∧ (∀ Z, P 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I₀ (segment I₀ r x y) t) ∧
      ∀ (φ : M → ℝ) (Φ ψ : ℝ → ℝ) {L S b p q l D : ℝ}
        (_hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
        (_hS : dist x y < S) (_hL : 0 ≤ L)
        (_hΦ : ContDiffAt ℝ 2 Φ (φ x)) (_hψ : ContDiffAt ℝ 2 ψ (dist x y))
        (_hl : l = deriv Φ (φ x)) (_hb : deriv (deriv Φ) (φ x) = -b * l)
        (_hp : p = dist x y * deriv ψ (dist x y) / ψ (dist x y))
        (_hq : q = (dist x y)^2 * deriv (deriv ψ) (dist x y) / ψ (dist x y))
        (_hp' : 0 ≤ p) (_hψpos : 0 < ψ (dist x y))
        (_hD : D = L * Real.exp (Φ (φ x)) * ψ (dist x y))
        (_hmax : IsLocalMax (TwoPoint.score φ (fun z ↦ Real.exp (Φ (φ z))) ψ L S) (x,y))
        (X Y : TangentSpace I₀ x),
        let dx := fderiv ℝ (localPotential E φ x) (chartAt E x x) X
        let dy := fderiv ℝ (localPotential E φ y) (chartAt E y y) (U Y)
        let Hx := Chart.realHessian (chartGamma E x) (localPotential E φ x) (chartAt E x x) X X
        let Hy := Chart.realHessian (chartGamma E y) (localPotential E φ y) (chartAt E y y) (U Y) (U Y)
        let δ := inner ℝ e Y - inner ℝ e X
        let d := dist x y
        dy - (1 + l * D) * dx = p * D / d * δ ∧
        Hy - (1 + l * D) * Hx ≤
          D / d^2 * (p * ‖Y-X‖^2 + (q-p) * δ^2 +
            2*p*l*d * dx * δ + (l^2-b*l) * d^2 * dx^2) +
            4*p*K*D * (‖X‖^2 + ‖Y‖^2) := by
  obtain ⟨K,R,hK,hR,hc,h⟩ := uniform_cost (I:=I₀) (M:=M)
  refine ⟨K,R,hK,hR,hc,?_⟩
  intro x y hp hR'
  obtain ⟨U,e,he,hP,hj⟩ := h x y hp hR'
  refine ⟨U,e,he,hP,?_⟩
  intro φ Φ ψ L S b p q l D hφ hS hL hΦ hψ hl hb hp hq hp' hψpos hD hmax X Y
  have hz := hj φ Φ ψ hφ hS hL hΦ hψ hl hb hp hq hp' hψpos hD hmax X Y
  obtain ⟨hx,hxx⟩ := chart_jet hφ X
  obtain ⟨hy,hyy⟩ := chart_jet hφ (U Y)
  dsimp only at hz
  rw [hxx,hyy,hx,hy] at hz
  exact hz

end MAKH.GeoPath
