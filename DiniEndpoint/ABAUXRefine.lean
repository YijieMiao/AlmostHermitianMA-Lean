module
public import DiniEndpoint.ABAUXTriple
/-!
# The first and last losses for the genuine weighted sequence

Two local inequalities enter the reduction. The decrease is required
only at an active maximum and the contact is required only on the
constructed interior comparison disk.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N j : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ : ℝ} {Ω : ℝ → ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

def cost (Ω : ℝ → ℝ) (r t : ℝ) := mu Ω t+(t*mu Ω t/r)^(1/3:ℝ)

theorem cost_step (Ω : ℝ → ℝ) (D₀ r : ℝ) (N j : ℕ) :
    cost Ω r (time (D₀*r) N (j+1)) = beta Ω D₀ r N j := by
  unfold cost beta time
  rw [show N-(j+1) = N-1-j by omega]

/-- A comparison of the weighted maxima at consecutive endpoints.
The threshold N may depend on the original smooth solution. -/
def EndpointDecrease (n : ℕ) (hw : IsPositiveForm J ωg)
    (Ω : ℝ → ℝ) (p : ℕ) (κ A C B D₀ c₁ C₁ δ : ℝ) : Prop :=
  ∀ (o F : M → ℝ) (f : ℝ → M → ℝ) (V : ℕ → ℕ → M → ℝ) (P K : ℝ),
    Original E o P K C → LogVolume n hw o F → ContMDiff I₀ 𝓘(ℝ) ∞ F → P/K ≤ δ →
    Regularized E F Ω (D₀*(P/K)) B f →
    (∀ N, Chain n hw o f (D₀*(P/K)) N (V N)) →
    ∀ᶠ N in atTop, ∀ j < N,
      let t := time (D₀*(P/K)) N (j+1)
      let Y := fun i => maximum E p K P κ A C (V N i)
      1/4 < Y (j+1) → Y (j+1)+c₁*(t/(P/K)) ≤ Y j+C₁*cost Ω (P/K) t

/-- Local horizontal and mixed variation estimates, restricted to
actual comparison points. -/
def ContactAtDisk (n : ℕ) (hw : IsPositiveForm J ωg) (Ω : ℝ → ℝ)
    (p : ℕ) (κ A C B D₀ H D G L U Q S W Z c δ : ℝ) : Prop :=
  ∀ (o F u v w : M → ℝ) (f : ℝ → M → ℝ) (K P t μ β ρ : ℝ)
    (x : M) (X z : TangentSpace I₀ x), P/K ≤ δ → β ≤ δ →
    ComparisonPoint n hw o F u v w f Ω (D₀*(P/K)) B p K P κ A C H D G t μ β ρ L U Q x X z →
    let m := maximum E p K P κ A C
    Nonempty (Contact (E × E) p S W L U Z c (max (m u-m v) 0) (m v) (m w) β)

theorem last_step [NeZero (finrank ℝ E)] (ho : Original E o P K C)
    (hΩ : CommonModulus Ω R) (hD : 0 < D₀) (ht : D₀*(P/K) ≤ R^2)
    (hc₁ : 0 < c₁) (hC : 0 ≤ C₁) (hA : 0 ≤ A) (hk : κ ∈ Icc 0 1)
    (hlarge : initialBound p A C + 3 < c₁*D₀)
    (hV : Chain n hw o f (D₀*(P/K)) N (V N)) (hN : 0 < N)
    (hdrop : ∀ j < N,
      let t := time (D₀*(P/K)) N (j+1)
      let Y := fun i => maximum E p K P κ A C (V N i)
      1/4 < Y (j+1) → Y (j+1)+c₁*(t/(P/K)) ≤ Y j+C₁*cost Ω (P/K) t) :
    LastStep (fun i => maximum E p K P κ A C (V N i)) (beta Ω D₀ (P/K) N) C₁ N := by
  let Y := fun i => maximum E p K P κ A C (V N i)
  have h₀ : Y 0 ∈ Icc 1 (initialBound p A C) := by
    unfold Y
    rw [hV.initial]
    exact initial_maximum ho p hA hk
  have hP := zero_lt_one.trans_le ho.positive
  have hr := div_pos hP (hP.trans_le ho.order)
  have hb := beta_nonneg hΩ.positive hD hr ht hΩ.nonnegative N
  have hf (i : ℕ) : 1/4 ≤ Y i := (max_attained (hV.smooth i) p K P κ A C).1
  refine ⟨h₀.1,fun i _ => hf i,fun i _ => hb i,hN,?_,initialBound p A C,c₁,D₀,h₀.2,hlarge,?_⟩
  · intro i hi
    change Y (i+1) ≤ Y i+_
    rcases le_or_gt (Y (i+1)) (1/4) with hlo|hhi
    · exact (hlo.trans (hf i)).trans (le_add_of_nonneg_right (mul_nonneg hC (hb i)))
    have he := hdrop i hi hhi
    rw [cost_step] at he
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg hc₁.le (div_nonneg (time_pos (mul_pos hD hr) _ _).le hr.le))) he
  · intro hh
    have he := hdrop (N-1) (by omega)
    dsimp only at he
    rw [Nat.sub_add_cancel hN,show time (D₀*(P/K)) N N = D₀*(P/K) by simp [time],
      mul_div_cancel_right₀ _ hr.ne'] at he
    rw [← cost_step,Nat.sub_add_cancel hN,
      show time (D₀*(P/K)) N N = D₀*(P/K) by simp [time]]
    exact he hh

theorem refinement (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (ho : Original E o P K C) (hi : LogVolume n hw o F)
    (hreg : Regularized E F Ω (D₀*(P/K)) B f)
    (hΩ : CommonModulus Ω R) (hD : 0 < D₀) (hR : D₀*(P/K) ≤ R^2)
    (hunit : D₀*(P/K) ≤ 1)
    (hjets : JetEstimate n hw H B G)
    (hpar : DiskParameters p κ A C B H D G L U Q)
    (hlevel : initialBound p A C + 1 ≤ H)
    (hV : Chain n hw o f (D₀*(P/K)) N (V N))
    (hlast : LastStep (fun i => maximum E p K P κ A C (V N i)) (beta Ω D₀ (P/K) N) C₁ N)
    (hcontact : ContactAtDisk n hw Ω p κ A C B D₀ H D G L U Q S W Z c δ)
    (hrδ : P/K ≤ δ) (hC : 0 ≤ C₁)
    (hsmall : C₁*(∑ j ∈ Finset.range N, beta Ω D₀ (P/K) N j) < 1)
    (hβ : ∀ j < N, let b := beta Ω D₀ (P/K) N j
      b ≤ δ ∧ b ≤ 1 ∧ D*b ≤ 1 ∧ 2*L*U*b ≤ 1/8) :
    Refinement (E × E) p S W L U Z c C₁
      (fun i => maximum E p K P κ A C (V N i)) (beta Ω D₀ (P/K) N) N := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  have hP := zero_lt_one.trans_le ho.positive
  have hT := mul_pos hD (div_pos hP (hP.trans_le ho.order))
  have h₀ := (initial_maximum ho p hpar.amplitude hpar.kappa).2
  have hb (i : ℕ) (hi' : i ≤ N) : maximum E p K P κ A C (V N i) ≤ H := by
    have he := (hlast.improved hC hsmall hi').le
    rw [hV.initial] at he
    exact he.trans ((add_le_add h₀ le_rfl).trans hlevel)
  refine ⟨hlast,?_⟩
  intro j hj hhigh
  obtain ⟨hbδ,hb₁,hbD,hs⟩ := hβ j (by omega)
  obtain ⟨ρ,x,X,z,hh⟩ := comparison_point hd hn hJ ho hi hreg hΩ hT hR hunit hjets
    hpar hV hj rfl rfl (cost_step Ω D₀ (P/K) N j).symm hb₁ hbD hs hb hhigh
  exact hcontact o F _ _ _ f K P _ _ _ ρ x X z hrδ hbδ hh

end MAKH.AB.Auxiliary
