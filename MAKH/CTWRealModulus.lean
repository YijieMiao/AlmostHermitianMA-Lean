module

public import MAKH.CTWRealLimit

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module Metric
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Abp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

/-- One order of oscillations in a fixed neighbourhood of each centre,
with a common modulus along all smooth solutions of the path. -/
def PathModulus (m n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : Prop :=
  ∀ p : M, ∃ U ∈ 𝓝 (chartAt E p p), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ →
      solution n hw hw φ (fun x ↦ (t:ℝ)*F x) b →
      ∀ y ∈ U, ∀ z ∈ U, dist y z < δ →
        dist (iteratedFDeriv ℝ m (localPotential E φ p) y)
          (iteratedFDeriv ℝ m (localPotential E φ p) z) < ε

variable {n : ℕ} {F : M → ℝ}
variable [CompactSpace M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Closedness with just a modulus at one finite order. The uniform
bound for the values comes from the established zero-order estimate. -/
theorem closed_of_modulus {m : ℕ} (hM : 2 ≤ m) (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hf : Continuous F) (hD : PathModulus m n hw F)
    (hboot : ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) m φ →
      solution n hw hw φ (fun p ↦ (t:ℝ)*F p) b → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ) :
    IsClosed (Parameters n hw F) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  choose U hU hbound using hD
  choose δ hδ hosc using fun p ↦ hbound p 1 zero_lt_one
  have hb (x : M) : ∃ r > 0, closedBall (chartAt E x x) r ⊆ (chartAt E x).target ∩ U x ∧
      r+r < δ x := by
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem ((chartAt E x).open_target.mem_nhds (mem_chart_target E x)) (hU x))
    refine ⟨min r (δ x/3),lt_min hr (by have := hδ x; positivity),
      (closedBall_subset_closedBall (min_le_left _ _)).trans hs,?_⟩
    linarith only [hδ x,min_le_right r (δ x/3)]
  choose r hr hsub hδ' using hb
  let V (x : M) := (chartAt E x).source ∩ (chartAt E x) ⁻¹' ball (chartAt E x x) (r x)
  have ho (x : M) : IsOpen (V x) := (chartAt E x).isOpen_inter_preimage isOpen_ball
  have hcov : univ ⊆ ⋃ x, V x :=
    fun x _ ↦ mem_iUnion.mpr ⟨x,mem_chart_source E x,mem_ball_self (hr x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho hcov
  let p := fun a : s ↦ a.val
  let K := fun a : s ↦ closedBall (chartAt E (p a) (p a)) (r (p a))
  have hK : CoordinateCover p K := by
    refine ⟨fun _ ↦ isCompact_closedBall _ _, fun _ ↦ convex_closedBall _ _,
      fun _ _ hz ↦ (hsub _ hz).1,fun x ↦ ?_⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨y,hy⟩,hxy.1,ball_subset_interior_closedBall hxy.2⟩
  obtain ⟨B,hB⟩ := (isCompact_range hf.abs).bddAbove
  apply IsSeqClosed.isClosed
  intro t t₀ ht hlim
  change ∀ i, ∃ (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ ∧
    solution n hw hw φ (fun x ↦ (t i:ℝ)*F x) b at ht
  choose φ β hm hsol using ht
  have hl (x : M) : Tendsto (fun i ↦ (t i:ℝ)*F x) atTop (𝓝 ((t₀:ℝ)*F x)) :=
    ((continuous_subtype_val.tendsto _).comp hlim).mul tendsto_const_nhds
  have hB' (i : ℕ) (x : M) : |(t i:ℝ)*F x| ≤ B := by
    rw [abs_mul,abs_of_nonneg (t i).property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (t i).property.2).trans (hB (mem_range_self x))
  obtain ⟨A,ha,hA⟩ := uniform_zero_order hd hJ hw hw B
  choose C hC hjet using fun a : s ↦ local_jet_bound (F := ℝ) m (chartAt E (p a) (p a))
    (hr (p a)) ha.le (show 0 ≤ (1:ℝ) by norm_num)
  obtain ⟨R,hR⟩ := (finite_range C).bddAbove
  have hkd (k : ℕ) (hk : k ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, ∀ x ∈ K a,
      ‖iteratedFDeriv ℝ k (localPotential E (φ i) (p a)) x‖ ≤ C := by
    refine ⟨max R 0,le_max_right _ _,fun i a x hx ↦ ?_⟩
    refine (hjet a (localPotential E (φ i) (p a))
      (fun y hy ↦ smooth_in_chart (hm i) (p a) y (hK.2.2.1 a hy)) ?_ ?_ k hk x hx).trans
        ((hR (mem_range_self a)).trans (le_max_left _ _))
    · intro y _
      obtain ⟨hl',hr'⟩ := ((hA _ _ _ (hsol i) (hB' i)).2 ((chartAt E (p a)).symm y)).1
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hl',hr'.trans ha.le⟩
    intro y hy z hz
    have hdist : dist y z < δ (p a) :=
      (dist_triangle y (chartAt E (p a) (p a)) z).trans_lt
        ((add_le_add (mem_closedBall.mp hy) (by rw [dist_comm]; exact mem_closedBall.mp hz)).trans_lt
          (hδ' (p a)))
    rw [← dist_eq_norm]
    exact (hosc (p a) (t i) _ _ (hm i) (hsol i) y (hsub _ hy).2 z (hsub _ hz).2 hdist).le
  have heq (a : s) (σ : ℕ → ℕ) : UniformEquicontinuous
      (fun i (x : K a) ↦ iteratedFDeriv ℝ m (localPotential E (φ (σ i)) (p a)) x) := by
    refine (Metric.uniformEquicontinuous_iff (F := fun i (x : K a) ↦
      iteratedFDeriv ℝ m (localPotential E (φ (σ i)) (p a)) x)).mpr fun ε hε ↦ ?_
    obtain ⟨d,hd',h⟩ := hbound (p a) ε hε
    refine ⟨d,hd',fun y z hyz i ↦ ?_⟩
    exact h _ _ _ (hm (σ i)) (hsol (σ i)) y (hsub _ y.property).2 z
      (hsub _ z.property).2 hyz
  obtain ⟨_,_,v,b,_,_,hv,h⟩ := finite_solution_limit (F := fun i x ↦ (t i:ℝ)*F x)
    (f := fun x ↦ (t₀:ℝ)*F x) hM hd hJ hw hw hsol hm hl hB' hK hkd heq
  exact ⟨v,b,hboot t₀ _ _ hv h,h⟩

end MAKH.CTW
