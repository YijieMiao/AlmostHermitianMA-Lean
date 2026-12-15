module
public import DiniEndpoint.ABAUXPathDiff
public import DiniEndpoint.ABLiftInterface
/-!
# Noncircular choice of disk parameters and the common smallness threshold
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

variable {R₀ C₀ B₀ ε₀ r : ℝ} {x : M} {X z : TangentSpace 𝓘(ℝ,E) x}
open OrbitCenter Largest
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000

variable {r₀ R' U₀ : ℝ}

def DiskInput (n : ℕ) (hw : IsPositiveForm J ωg) (p : ℕ)
    (κ A C B H D G C₀ δ : ℝ) : Prop :=
  ∃ r R U₀ : ℝ, 0 < r ∧ 1 ≤ R ∧
    ∀ (o F u v w : M → ℝ) (f : ℝ → M → ℝ) (Ω : ℝ → ℝ)
      (T K P t μ β ρ L U Q Z : ℝ) (x : M) (X z : TangentSpace I₀ x),
    ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z →
    DiskParameters p κ A C B H D G L U Q → P/K ≤ δ → β < r → t ≤ μ →
    L^3*β ≤ 1 → U₀ ≤ U → diffCost p A C H B D G+2*L*U ≤ Z →
    mixCost R R D G H L A C ≤ Z → fibreCost R G H L U ≤ Z → Q ≤ Z → 2*L*U ≤ Z →
    U*(1/L+√μ)+U/L ≤ coercion κ C₀ →
    let m := maximum E p K P κ A C
    Nonempty (Contact (E × E) p G (phaseBound A C) L U Z (coercion κ C₀)
      (max (m u-m v) 0) (m v) (m w) β)

theorem dyadic_cost_lower (hΩ : CommonModulus Ω R) (ht : 0 < t)
    (h₁ : t ≤ 1) (h₂ : t ≤ R^2) : t ≤ mu Ω t := by
  have h := hΩ.nonnegative _ ⟨Real.sqrt_pos.mpr ht,
    Real.sqrt_le_iff.mpr ⟨hΩ.positive.le,h₂⟩⟩
  have he := Real.rpow_le_rpow_of_exponent_ge ht h₁ (by norm_num : (1/4:ℝ) ≤ 1)
  rw [Real.rpow_one] at he
  exact he.trans (le_add_of_nonneg_left h)

private theorem large_L (hU : 0 ≤ U) (hL : max 1 (5*U) < L) : U+4*U*L^2 < L^3 := by
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hL
  have hs : 1 ≤ L^2 := one_le_pow₀ h₀.le
  linarith only [mul_lt_mul_of_pos_right h₁ (zero_lt_one.trans_le hs),
    mul_le_mul_of_nonneg_left hs hU]

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem Regime.disk_choices (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ)
    (hΩ : CommonModulus Ω R) (hD : 0 < D₀) (hr₀ : 0 < r₀)
    (hdisk : DiskInput n hw p κ A C B H D G C₀ δ) :
    ∃ L U Q Z δ' : ℝ, 0 < δ' ∧ δ' ≤ r₀ ∧ DiskParameters p κ A C B H D G L U Q ∧
      Choices p G (phaseBound A C) L U Z (coercion κ C₀) ∧
      ContactAtDisk n hw Ω p κ A C B D₀ H D G L U Q G (phaseBound A C) Z (coercion κ C₀) δ' := by
  obtain ⟨hp,hk,hA,hD',hc,he⟩ := hrg.bounds
  obtain ⟨r,R',U₀,hr,_,hgraph⟩ := hdisk
  let Q := phaseConstant G (2*D) A C
  let U := max (max (4*D) (8*H)) (max (H*Q) U₀)
  have h₀ : 4*D ≤ U := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : 8*H ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : H*Q ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : U₀ ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hU : 0 ≤ U := by linarith only [hD',h₀]
  obtain ⟨L,hL,μ₀,hμ₀,hchoice,hsmall⟩ := choose_parameters p G (phaseBound A C)
    U (coercion κ C₀) (max 1 (5*U)) hrg.hessian.le hU hc
  have hL' := (max_lt_iff.mp hL).1
  have hpar : DiskParameters p κ A C B H D G L U Q :=
    ⟨hp,hk,hA,hrg.regularizer,hrg.height,hrg.jets,hrg.hessian,rfl,hL'.le,h₀,h₁,h₂,large_L hU hL⟩
  let Z := max (max (mixCost R' R' D G H L A C) (fibreCost R' G H L U))
    (max Q (diffCost p A C H B D G+2*L*U))
  have hm : mixCost R' R' D G H L A C ≤ Z := (le_max_left _ _).trans (le_max_left _ _)
  have hf : fibreCost R' G H L U ≤ Z := (le_max_right _ _).trans (le_max_left _ _)
  have hQ : Q ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have hZ : diffCost p A C H B D G+2*L*U ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hz : 2*L*U ≤ Z := (le_add_of_nonneg_left he).trans hZ
  let δ' := min (min (min r₀ δ) (min (r/2) μ₀)) (min (R^2/D₀) (1/L^3))
  have hR := hΩ.positive
  have hδ := hrg.positive
  have hleft : δ' ≤ min (min r₀ δ) (min (r/2) μ₀) := min_le_left _ _
  have hright : δ' ≤ min (R^2/D₀) (1/L^3) := min_le_right _ _
  obtain ⟨ha,hb⟩ := le_min_iff.mp hleft
  obtain ⟨ha₀,ha₁⟩ := le_min_iff.mp ha
  obtain ⟨hb₀,hb₁⟩ := le_min_iff.mp hb
  obtain ⟨hc₀,hc₁⟩ := le_min_iff.mp hright
  refine ⟨L,U,Q,Z,δ',by unfold δ'; positivity,ha₀,hpar,
    hchoice Z ((by positivity : 0 ≤ 2*L*U).trans hz),?_⟩
  intro o F u v w f K P t μ β ρ x X z hr' hβ h
  have hT : D₀*(P/K) ≤ R^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (hr'.trans hc₀)
  have ht : t ≤ μ := by
    rw [h.cost]
    exact dyadic_cost_lower hΩ h.positive h.small (by linarith only [h.positive,h.top,hT])
  have hs : L^3*β ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < L^3)).mp (hβ.trans hc₁)
  exact hgraph o F u v w f Ω _ K P t μ β ρ L U Q Z x X z h hpar (hr'.trans ha₁)
    ((hβ.trans hb₀).trans_lt (half_lt_self hr)) ht hs h₃ hZ hm hf hQ hz
    (hsmall μ (h.majorant.trans (hβ.trans hb₁)))

end MAKH.AB.Auxiliary
