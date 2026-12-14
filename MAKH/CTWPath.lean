module

public import MAKH.CTWPathLimit
public import MAKH.AlmostRatio

@[expose] public section

/-!
# The continuity path (6.1) of Chu–Tosatti–Weinkove

The path uses a single background and the actual exterior-power equation.
Smoothness is required at parameters in the set. The a priori estimates
needed in the closedness argument are stated explicitly.
-/

noncomputable section

open Bundle Filter Topology Set Module Metric
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Abp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

/-- Parameters admitting normalized smooth solutions of (6.1). -/
def Parameters (n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : Set (Icc (0:ℝ) 1) :=
  {t | ∃ (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ ∧
    solution n hw hw φ (fun x ↦ (t:ℝ)*F x) b}

/-- A local version of the bounds used from CTW Theorem 1.2. The
neighborhood may vary with the chart. The bound may vary with the order.
No interval of solvability or initial bounds on the constants are required. -/
def PathBounds (n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : Prop :=
  ∀ p : M, ∃ U ∈ 𝓝 (chartAt E p p), ∀ k : ℕ, ∃ C : ℝ,
    ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ →
      solution n hw hw φ (fun x ↦ (t:ℝ)*F x) b →
      ∀ z ∈ U, ‖iteratedFDeriv ℝ (k+1) (localPotential E φ p) z‖ ≤ C

variable {n : ℕ} {F : M → ℝ}

theorem path_zero [Nonempty M] [IsManifold 𝓘(ℝ,E) ∞ M] (hw : IsPositiveForm J ωg) (F : M → ℝ) :
    (⟨0,by simp⟩ : Icc (0:ℝ) 1) ∈ Parameters n hw F := by
  refine ⟨0,0,contMDiff_const,contMDiff_const,?_,?_,?_⟩
  · simp [Pi.zero_def]
  · intro x X hX
    rw [zero_potentialForm]
    exact center_positive hw x X hX
  · intro x
    simp [zero_potentialForm]

variable [CompactSpace M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Closedness on the actual interval, conditional on local positive-order
estimates. Compactness of the manifold converts them to estimates on one
finite cover, independently of the chosen converging sequence. -/
theorem path_closed (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hf : Continuous F) (hD : PathBounds n hw F) :
    IsClosed (Parameters n hw F) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  choose U hU hbound using hD
  have hb (x : M) : ∃ r > 0, closedBall (chartAt E x x) r ⊆ (chartAt E x).target ∩ U x :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem ((chartAt E x).open_target.mem_nhds (mem_chart_target E x)) (hU x))
  choose r hr hsub using hb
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
  have hkd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, ∀ x ∈ K a,
      ‖iteratedFDeriv ℝ (k+1) (localPotential E (φ i) (p a)) x‖ ≤ C := by
    choose C hc using fun a : s ↦ hbound (p a) k
    obtain ⟨R,hR⟩ := (finite_range C).bddAbove
    exact ⟨max R 0,le_max_right _ _,fun i a x hx ↦
      (hc a (t i) _ _ (hm i) (hsol i) x (hsub _ hx).2).trans
        ((hR (mem_range_self a)).trans (le_max_left _ _))⟩
  obtain ⟨_,_,v,b,_,_,hv,h⟩ := smooth_solution_limit (F := fun i x ↦ (t i:ℝ)*F x)
    (f := fun x ↦ (t₀:ℝ)*F x) hd hJ hw hw hsol hm hl hB' hK hkd
  exact ⟨v,b,hv,h⟩

/-- The right endpoint follows from the estimates and relative openness. -/
theorem endpoint_of_open (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hf : Continuous F) (hD : PathBounds n hw F)
    (ho : IsOpen (Parameters n hw F)) :
    ∃ (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ ∧ solution n hw hw φ F b := by
  have he := IsClopen.eq_univ ⟨path_closed hd hJ hw hf hD,ho⟩ ⟨_,path_zero hw F⟩
  have h : (⟨1,by simp⟩ : Icc (0:ℝ) 1) ∈ Parameters n hw F := he.symm ▸ mem_univ _
  simpa [Parameters] using h

/-- Transfer a solvability result in the single-background formulation
to arbitrary smooth positive reference forms, including uniqueness. -/
theorem two_background (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F)
    (h : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
      ∃ (u : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ solution n hw hw u f b) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 := by
  obtain ⟨G,hG⟩ := (background_ratio hd hJ hw hχ).exists
  obtain ⟨u,b,hu,hsol⟩ := h (F-G) (hF.sub (background_ratio_smooth hd hJ hw hχ hG))
  have hs : solution n hw hχ u F b := by
    refine ⟨hsol.1,hsol.2.1,hsol.2.2.1,fun x ↦ ?_⟩
    rw [hsol.2.2.2 x,hG x,smul_smul,← Real.exp_add,Pi.sub_apply,sub_add_eq_add_sub,sub_add_cancel]
  refine ⟨(u,b),⟨hu,hs⟩,fun w hw' ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := solution_unique hd hJ hw hχ hw'.2 hs
  exact Prod.ext h₁ h₂

end MAKH.CTW
