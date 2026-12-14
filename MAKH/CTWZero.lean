module

public import MAKH.AbpGlobal

@[expose] public section

/-!
# MA §2.1. Reducing the C⁰ bound to an integral bound

Use zero as a potential with its own background density. In the
one-sided contact estimate the lower bound on the unknown potential
may be chosen to be its actual depth d. If d is large, the extra
factor d in each of the m coordinate directions absorbs this dependence.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.AH MAKH.Intrinsic MAKH.Chart Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

/-- The large-depth case. The constant is independent of the depth d. -/
theorem depth_cancel {a D ρ V d I : ℝ} (m : ℕ)
    (ha : 0 < a) (hρ : 0 < ρ) (hV : 0 < V) (hd : a+1 ≤ d)
    (h : ρ ^ m * ((a / (4*(d+a+1))) ^ m * V) * d ^ (m+1) ≤ 2 * D * I) :
    d ≤ (2*D / (ρ ^ m * ((a/8) ^ m * V))) * I := by
  have hd' : 0 < d := by linarith
  have hs : a/8 ≤ a/(4*(d+a+1)) * d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hd ha.le]
  have ht : 0 < ρ ^ m * ((a/8) ^ m * V) := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm d]
  refine le_trans ?_ h
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs m) hV.le)
    (pow_nonneg hρ.le m)) hd'.le
  refine he.trans_eq ?_
  rw [mul_pow,pow_succ]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [Nonempty M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [Nonempty M] [FiniteDimensional ℝ E] in
theorem zero_potentialForm (J : M → E → E →L[ℝ] E)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M) :
    potentialForm 0 J Ω x = Ω x := by
  ext X Y
  rw [potentialForm_apply]
  have hc : dc (J x) (localPotential E (0 : M → ℝ) x) = 0 := by
    ext z V
    simp [dc,localPotential,Function.comp_def]
  simp [complexHessian,type11,ddc,hc]

omit [CompactSpace M] in
/-- The zero comparison potential is a genuine solution for the smooth
background forms. Its right-hand side need not obey the data bound K. -/
theorem zero_solution (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ G : M → ℝ, solution n hw hχ (0 : C(M,ℝ)) G 0 := by
  obtain ⟨G,hG⟩ := (background_ratio hd hJ hw hχ).exists
  change ∃ G, solution n hw hχ (0 : M → ℝ) G 0
  refine ⟨G,contMDiff_const,?_,?_,?_⟩
  · simp [Pi.zero_def]
  · intro x X hX
    rw [zero_potentialForm]
    exact center_positive hw x X hX
  · intro x
    simpa only [add_zero,zero_potentialForm] using hG x

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E] in
private theorem depth_witness (φ : C(M,ℝ)) (hn : sSup (range φ) = 0) :
    ∃ y, 0 - φ y = ‖φ‖ := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty φ.continuous.norm.continuousOn
  have he : ‖φ t‖ = ‖φ‖ := le_antisymm (φ.norm_coe_le_norm t)
    ((φ.norm_le (norm_nonneg _)).mpr (fun y ↦ ht (mem_univ y)))
  have ht0 : φ t ≤ 0 := (le_csSup (isCompact_range φ.continuous).bddAbove
    (mem_range_self t)).trans_eq hn
  rw [Real.norm_eq_abs,abs_of_nonpos ht0] at he
  exact ⟨t,by rwa [zero_sub]⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M]

/-- No prior bound on φ is needed. If its depth exceeds the fixed threshold
then it is bounded linearly by its L¹ norm in one fixed finite atlas. -/
theorem depth_to_integral (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ (W : List (M × ℝ)) (A C : ℝ), 0 < A ∧ 0 < C ∧
      (∀ P ∈ W, validPatch E P) ∧
      (∀ q, ∃ P ∈ W, q ∈ (chartAt E P.1).source ∧
        chartAt E P.1 q ∈ closedBall (chartAt E P.1 P.1) P.2) ∧
      ∀ (φ : C(M,ℝ)) (F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
        (∀ x, |F x| ≤ K) → A ≤ ‖φ‖ →
        ‖φ‖ ≤ C * ∫ x, |φ x| ∂atlasMeasure μ W := by
  obtain ⟨W,a,D,ρ,ha,hD,hρ,hW,hcover⟩ := uniform_charts hd hJ hw hχ K
  obtain ⟨G,hG⟩ := zero_solution hd hJ hw hχ
  let m := finrank ℝ E
  have hV : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨W,a+1,2*D/(ρ^m*((a/8)^m*μ.real (ball (0:E) 1))),by positivity,
    by positivity,hW,?_,?_⟩
  · intro q
    obtain ⟨P,hP,_,h⟩ := hcover q
    exact ⟨P,hP,h.1,h.2.2.2.1⟩
  intro φ F b hs hF hdepth
  have hpos : 0 < ‖φ‖ := by linarith
  have hlo (y : M) : -‖φ‖ ≤ φ y := (abs_le.mp (show |φ y| ≤ ‖φ‖ from
    (Real.norm_eq_abs (φ y)) ▸ φ.norm_coe_le_norm y)).1
  have hzero (y : M) : -‖φ‖ ≤ (0 : C(M,ℝ)) y := neg_nonpos.mpr (norm_nonneg _)
  have hi := one_sided_integral μ ha hD hρ hcover hs hG hF hpos.le hlo hzero
    hpos (depth_witness φ hs.2.1)
  apply depth_cancel m ha hρ hV hdepth
  simpa only [ContinuousMap.zero_apply,sub_zero] using hi

/-- A uniform integral estimate in the chosen atlas suffices for the
full pointwise bound. The right hand sides need not share a modulus. -/
theorem c0_of_atlas_integral (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ)
    (hI : ∀ W : List (M × ℝ), (∀ P ∈ W, validPatch E P) →
      ∃ L : ℝ, ∀ (φ : C(M,ℝ)) (F : M → ℝ) (b : ℝ),
        solution n hw hχ φ F b → (∀ x, |F x| ≤ K) → (∫ x, |φ x| ∂atlasMeasure μ W) ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 := by
  obtain ⟨W,A,B,hA,hB,hW,_,h⟩ := depth_to_integral μ hd hJ hw hχ K
  obtain ⟨L,hL⟩ := hI W hW
  refine ⟨max A (B*L),lt_max_of_lt_left hA,?_⟩
  intro φ F b hs hF y
  let v : C(M,ℝ) := ⟨φ,hs.1.continuous⟩
  have hv : ‖v‖ ≤ max A (B*L) := by
    rcases le_total ‖v‖ A with h'|h'
    · exact h'.trans (le_max_left _ _)
    · exact ((h v F b hs hF h').trans
        (mul_le_mul_of_nonneg_left (hL v F b hs hF) hB.le)).trans (le_max_right _ _)
  have ht := (v.norm_coe_le_norm y).trans hv
  rw [Real.norm_eq_abs] at ht
  exact ⟨(abs_le.mp ht).1,(le_csSup (isCompact_range v.continuous).bddAbove
    (mem_range_self y)).trans_eq hs.2.1⟩

end MAKH.Abp
