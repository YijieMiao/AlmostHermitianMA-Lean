module
public import DiniEndpoint.ABAUXDrift
public import DiniEndpoint.ABLLDiff
/-!
# Geometric parameters and the perturbative scale
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

variable {R₀ C₀ B₀ ε₀ r : ℝ} {x : M} {X z : TangentSpace I₀ x}
open OrbitCenter Largest
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000

def coercion (κ C₀ : ℝ) := κ/(8*C₀)/8

def diffCost (p : ℕ) (A C H B D G : ℝ) :=
  drift p H (phaseBound A C)*phaseConstant G (2*D) A C +
  p*(Real.exp (p*phaseBound A C)*H^p)*(2*B+2*gradCost B D)

structure Regime (n : ℕ) (hw : IsPositiveForm J ωg) (p : ℕ)
    (κ ε₀ A C B H D G R₀ C₀ B₀ δ : ℝ) : Prop where
  geo : GeoBounds n hw R₀ C₀ B₀
  coeff : Weights p κ ε₀ A B₀
  regularizer : 1 ≤ B
  height : 2 ≤ H
  init : initialBound p A C + 2 ≤ H
  jets : D = 2*(8*B)+H
  hessian : 0 < G
  top : TopEstimate n hw H B G
  jet : JetEstimate n hw H B G
  positive : 0 < δ
  unit : δ ≤ 1
  grad : D*δ ≤ 1
  high : ∀ (P K l h : ℝ), 1 ≤ P → P ≤ K → P/K ≤ δ →
    ratio A C*K ≤ l → 1 ≤ h → h ≤ Real.exp (2*A*C) →
    P ≤ l ∧ 3/2+√P*R₀ ≤ ε₀/h*l ∧
    n*A*h+B₀*A^2*h^2*P/l ≤ κ*(l/(2*C₀))/P/2

theorem regime (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hB : 1 ≤ B) (C : ℝ) :
    ∃ (p : ℕ) (κ ε₀ A H D G R₀ C₀ B₀ δ : ℝ), Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ := by
  obtain ⟨R₀,C₀,B₀,hgeo⟩ := uniform_geo hd hJ hw hg
  obtain ⟨p,κ,ε₀,A,hcoeff⟩ := weights hgeo.bone
  obtain ⟨r,hr,hh⟩ := high_threshold n C hgeo.raw_nonneg hgeo.cone hgeo.bone hcoeff
  let H := max 2 (initialBound p A C + 2)
  have hH : 2 ≤ H := le_max_left _ _
  obtain ⟨G,hG,ht,hj⟩ := top_estimate hd hn hJ hw hg hH hB
  let D := 2*(8*B)+H
  have hD : 0 < D := by unfold D; positivity
  let δ := min r (min 1 (1/D))
  have hs : δ ≤ min 1 (1/D) := min_le_right _ _
  refine ⟨p,κ,ε₀,A,H,D,G,R₀,C₀,B₀,δ,hgeo,hcoeff,hB,hH,le_max_right _ _,rfl,
    hG,ht,hj,by unfold δ; positivity,(le_min_iff.mp hs).1,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hD).mp (le_min_iff.mp hs).2
  · exact fun P K l h hP hK hδ => hh P K l h hP hK (hδ.trans (min_le_left _ _))

variable (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ)
include hrg

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem Regime.bounds :
    0 < p ∧ κ ∈ Icc 0 1 ∧ 0 ≤ A ∧ 0 ≤ D ∧ 0 < coercion κ C₀ ∧
      0 ≤ diffCost p A C H B D G := by
  have hB := hrg.regularizer
  have hC := hrg.geo.cone
  have hκ := hrg.coeff.positive
  have hA := hrg.coeff.amplitude
  have hH := hrg.height
  have hG := hrg.hessian
  have hD : 0 ≤ D := by rw [hrg.jets]; positivity
  refine ⟨lt_trans zero_lt_one hrg.coeff.power,⟨hκ.le,hrg.coeff.bounded.trans (by norm_num)⟩,zero_le_one.trans hA,hD,
    by unfold coercion; positivity,?_⟩
  unfold diffCost drift phaseConstant gradCost
  positivity

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem Regime.scales (hP : 0 < P) (hK : 0 < K) (ht : 0 < t) (ht' : t ≤ 1)
    (hμ : 0 < μ) (hβ : β = μ+(t*μ/(P/K))^(1/3:ℝ)) (hb : β ≤ δ) :
    μ ≤ β ∧ √(K*t*μ) ≤ √P*β ∧ (8*B)*t*μ ≤ 1 ∧ D*√(K*t*μ) ≤ √P := by
  obtain ⟨hle,h3⟩ := cube_cost hP hK ht hμ rfl hβ
  have hb' := hb.trans hrg.unit
  have h₀ := hμ.trans_le hle
  have he : √(K*t*μ) ≤ √P*β := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hP.le]
    exact ⟨by positivity,h3.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h₀.le hb' (by decide : 2 ≤ 3)) hP.le)⟩
  have hD := hrg.bounds.2.2.2.1
  have h₁ := (mul_le_mul_of_nonneg_left hb hD).trans hrg.grad
  refine ⟨hle,he,?_,?_⟩
  · rw [mul_assoc]
    have h₈ : 8*B ≤ D := by linarith only [hrg.jets,hrg.regularizer,hrg.height]
    exact (mul_le_mul h₈ ((mul_le_of_le_one_left hμ.le ht').trans hle)
      (mul_pos ht hμ).le hD).trans h₁
  · refine (mul_le_mul_of_nonneg_left he hD).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h₁

end MAKH.AB.Auxiliary
