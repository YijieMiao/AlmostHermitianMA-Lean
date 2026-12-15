module
public import DiniEndpoint.ABAUXData
/-!
# Comparison points at consecutive dyadic scales

The regularization, two auxiliary equations, and all the inequalities
needed to take the interior maximum belong to the same triple.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B μ β ρ t L U Q : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

structure ComparisonPoint (n : ℕ) (hw : IsPositiveForm J ωg)
    (o F u v w : M → ℝ) (f : ℝ → M → ℝ) (Ω : ℝ → ℝ)
    (T B : ℝ) (p : ℕ) (K P κ A C H D G t μ β ρ L U Q : ℝ)
    (x : M) (X z : TangentSpace I₀ x) : Prop where
  initial : LogVolume n hw o F
  original : Original E o P K C
  reg : Regularized E F Ω T B f
  current : LogVolume n hw v (fun y => f t y+(v y-u y)/t)
  next : LogVolume n hw w (fun y => f (2*t) y+(w y-v y)/(2*t))
  priorJets : JetBound E o u P K C D G t μ
  jets : JetBound E o v P K C D G t μ
  nextJets : JetBound E o w P K C D G t μ
  priorBound : maximum E p K P κ A C u ≤ H
  bound : maximum E p K P κ A C v ≤ H
  nextBound : maximum E p K P κ A C w ≤ H
  active : 1/4 < maximum E p K P κ A C v
  positive : 0 < t
  top : 2*t ≤ T
  small : t ≤ 1
  cost : μ = mu Ω t
  doubling : mu Ω (2*t) ≤ 2*μ
  muPositive : 0 < μ
  majorant : μ ≤ β
  unitCost : β ≤ 1
  cube : K*t*μ ≤ P*β^3
  radius : 0 < ρ
  radiusEq : K*ρ^2*L^2*β = t*μ
  peak : Peak p u v w (phase E P κ A C v)
    (fun y => cap p (maximum E p K P κ A C v) (phase E P κ A C v y))
    K t μ β ρ L U (max (maximum E p K P κ A C u - maximum E p K P κ A C v) 0)
    (maximum E p K P κ A C v) x X z
  penalty : cap p (maximum E p K P κ A C v) (phase E P κ A C v x) +
    L^3*β - hessian I₀ v x X X/K ≤ (16*H*L*U + L^3)*β
  close : |phase E P κ A C v x - phase E P κ A C w (riemannianExp I₀ M x z)| ≤ Q*β

variable {hw : IsPositiveForm J ωg}

/-- Constants used to choose the comparison disk. The scale cost must
be small relative to the constants already fixed. -/
structure DiskParameters (p : ℕ) (κ A C B H D G L U Q : ℝ) : Prop where
  exponent : 0 < p
  kappa : κ ∈ Icc 0 1
  amplitude : 0 ≤ A
  regularizer : 1 ≤ B
  height : 2 ≤ H
  jets : D = 2*(8*B)+H
  hessian : 0 < G
  phaseCost : Q = phaseConstant G (2*D) A C
  large : 1 ≤ L
  geometry : 4*D ≤ U
  power : 8*H ≤ U
  variation : H*Q ≤ U
  boundary : U+4*U*L^2 < L^3

/-- Uniform bounds on jets whenever the score is below the cap. -/
def JetEstimate (n : ℕ) (hw : IsPositiveForm J ωg) (H B G : ℝ) : Prop :=
  ∀ (p : ℕ) (o v F : M → ℝ) (P K κ A C t μ : ℝ),
    Original E o P K C → LogVolume n hw v F →
    0 < p → 0 ≤ κ → 0 < t → 0 < μ → maximum E p K P κ A C v ≤ H →
    (∀ x, |v x-o x| ≤ (8*B)*t*μ) → (8*B)*t*μ ≤ 1 →
    (2*(8*B)+H)*√(K*t*μ) ≤ √P →
    JetBound E o v P K C (2*(8*B)+H) G t μ

theorem jets (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hH : 2 ≤ H) (hB : 1 ≤ B) :
    ∃ G : ℝ, 0 < G ∧ JetEstimate n hw H B G := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨R,hR,h⟩ := jet_from_maximum (n:=n) hJ hw hg
  refine ⟨H+2+2*R,by linarith,?_⟩
  intro p o v F P K κ A C t μ ho hv hp hk ht hμ hm hc h₁ h₂
  exact h p o v F P K κ A C (8*B) H t μ ho.smooth hv hp ho.positive ho.order hk
    (by linarith) (by positivity) ht hμ ho.value ho.gradient
    (ho.hess.trans (mul_le_mul_of_nonneg_right hH (by linarith only [ho.size]))) hm hc h₁ h₂

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M] in
theorem Chain.has_log (h : Chain n hw o f T N V) (ho : LogVolume n hw o F)
    (i : ℕ) (hi : i ≤ N) : ∃ g, LogVolume n hw (V i) g := by
  cases i with
  | zero => rw [h.initial]; exact ⟨_,ho⟩
  | succ i => exact ⟨_,h.step i hi⟩

theorem cube_cost {r : ℝ} (hP : 0 < P) (hK : 0 < K) (ht : 0 < t)
    (hμ : 0 < μ) (hr : r = P/K) (hβ : β = μ+(t*μ/r)^(1/3:ℝ)) :
    μ ≤ β ∧ K*t*μ ≤ P*β^3 := by
  subst r
  let a := t*μ/(P/K)
  have ha : 0 ≤ a := by unfold a; positivity
  have he : (a^(1/3:ℝ))^3 = a := by
    simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow ha
      (by decide : (3:ℕ) ≠ 0)
  rw [hβ]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have h := pow_le_pow_left₀ (Real.rpow_nonneg ha (1/3:ℝ)) (le_add_of_nonneg_left hμ.le) 3
  rw [he] at h
  exact (show K*t*μ = P*a by unfold a; field_simp).trans_le
    (mul_le_mul_of_nonneg_left h hP.le)

end MAKH.AB.Auxiliary
