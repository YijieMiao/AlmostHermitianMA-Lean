module

public import MAKH.AbpIntegral
public import MAKH.Compactness

@[expose] public section

/-!
# Relative ABP stability of two solutions on a compact manifold

A finite atlas is chosen before the pair of solutions. The measure is
the finite sum of its coordinate measures. The estimates require a lower
bound on the normalized potentials, exactly where the manuscript uses
the prior C⁰ estimate.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {K a D ρ K₀ d : ℝ} {W : List (M × ℝ)}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem ChartBound.mono {p q : M} {R a' D' : ℝ} (h : ChartBound n hw hχ K a D p q R)
    (ha : a' ≤ a) (hD : D ≤ D') : ChartBound n hw hχ K a' D' p q R := by
  obtain ⟨hs,hr,ht,hq,hjac⟩ := h
  refine ⟨hs,hr,ht,hq,?_⟩
  intro φ v F G b c hφ hv hF δ ε hδ hδ' hε hε' x hx
  exact (hjac φ v F G b c hφ hv hF δ ε hδ (hδ'.trans ha) hε hε' x hx).trans hD

variable [CompactSpace M] [Nonempty M]

/-- One perturbation size for all possible moving centers. The common
positive lower bound on the radii is needed for the integral comparison. -/
theorem uniform_charts (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ (W : List (M × ℝ)) (a D ρ : ℝ), 0 < a ∧ 0 < D ∧ 0 < ρ ∧
      (∀ P ∈ W, validPatch E P) ∧
      ∀ q, ∃ P ∈ W, ρ ≤ P.2 ∧ ChartBound n hw hχ K a D P.1 q P.2 := by
  let Q := fun s : Set M ↦ ∃ (W : List (M × ℝ)) (a D ρ : ℝ), 0 < a ∧ 0 < D ∧ 0 < ρ ∧
      (∀ P ∈ W, validPatch E P) ∧
      ∀ q ∈ s, ∃ P ∈ W, ρ ≤ P.2 ∧ ChartBound n hw hχ K a D P.1 q P.2
  suffices h : Q univ by simpa only [Q, mem_univ, forall_const] using h
  apply isCompact_univ.induction_on (p := Q)
  · exact ⟨[],1,1,1,one_pos,one_pos,one_pos,by simp,by simp⟩
  · rintro s t hst ⟨W,a,D,ρ,ha,hD,hρ,hW,h⟩
    exact ⟨W,a,D,ρ,ha,hD,hρ,hW,fun q hq ↦ h q (hst hq)⟩
  · rintro s t ⟨W,a,D,ρ,ha,hD,hρ,hW,h⟩ ⟨V,b,C,r,hb,hC,hr,hV,g⟩
    refine ⟨W ++ V,min a b,max D C,min ρ r,lt_min ha hb,lt_max_of_lt_left hD,
      lt_min hρ hr, ?_, ?_⟩
    · intro P hP
      exact (List.mem_append.mp hP).elim (hW P) (hV P)
    · intro q hq
      rcases hq with hq|hq
      · obtain ⟨P,hP,hR,hb'⟩ := h q hq
        exact ⟨P,List.mem_append.mpr (Or.inl hP),(min_le_left _ _).trans hR,
          hb'.mono (min_le_left _ _) (le_max_left _ _)⟩
      · obtain ⟨P,hP,hR,hb'⟩ := g q hq
        exact ⟨P,List.mem_append.mpr (Or.inr hP),(min_le_right _ _).trans hR,
          hb'.mono (min_le_right _ _) (le_max_right _ _)⟩
  · intro p _
    obtain ⟨a,D,R,ha,hD,h⟩ := local_chart_bound hd hJ hw hχ K p
    have hp := h.self_of_nhds
    refine ⟨_,mem_nhdsWithin_of_mem_nhds h,[(p,R)],a,D,R,ha,hD,hp.2.1,?_,?_⟩
    · intro P hP
      rw [List.mem_singleton.mp hP]
      exact ⟨hp.2.1,hp.2.2.1⟩
    · exact fun q hq ↦ ⟨(p,R),by simp,le_rfl,hq⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M]

omit [Nonempty M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem atlas_integral {p q : M} {R : ℝ} (hW : (p,R) ∈ W) (hp : validPatch E (p,R))
    (hq : chartAt E p q ∈ closedBall (chartAt E p p) R)
    (hρ : 0 < ρ) (hR : ρ ≤ R) {g : M → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    ρ ^ finrank ℝ E * (∫ x in ball 0 1, chartRead E p q R g x ∂μ) ≤
      ∫ y, g y ∂atlasMeasure μ W := by
  have hl : patchMeasure μ (p,R) ≤ atlasMeasure μ W := by
    induction W with
    | nil => simp at hW
    | cons P W ih =>
      change patchMeasure μ (p,R) ≤ patchMeasure μ P + atlasMeasure μ W
      rcases List.mem_cons.mp hW with h|h
      · exact Measure.le_add_right (congrArg (patchMeasure μ) h).le
      · exact Measure.le_add_left (ih h)
  have hi : IsFiniteMeasure (atlasMeasure μ W) := atlasMeasure_finite μ W
  have hgi : Integrable g (atlasMeasure μ W) := by
    exact memLp_one_iff_integrable.mp
      (ContinuousMap.memLp (atlasMeasure μ W) ℝ (⟨g,hg⟩ : C(M,ℝ)))
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hR _)
    (integral_nonneg (fun _ ↦ hn _))) ((patch_integral μ hp hq hg hn).trans ?_)
  exact integral_mono_measure hl (ae_of_all _ hn) hgi

omit [Nonempty M] in
theorem one_sided_integral (ha : 0 < a) (hD : 0 < D) (hρ : 0 < ρ)
    (hcover : ∀ q, ∃ P ∈ W, ρ ≤ P.2 ∧ ChartBound n hw hχ K a D P.1 q P.2)
    {φ v : C(M,ℝ)} {F G : M → ℝ} {b c : ℝ}
    (hφ : solution n hw hχ φ F b) (hv : solution n hw hχ v G c)
    (hF : ∀ y, |F y| ≤ K) (hK : 0 ≤ K₀)
    (hφlo : ∀ y, -K₀ ≤ φ y) (hvlo : ∀ y, -K₀ ≤ v y)
    (hd : 0 < d) (hwit : ∃ y, v y - φ y = d) :
    ρ ^ finrank ℝ E * ((a / (4 * (K₀+a+1))) ^ finrank ℝ E * μ.real (ball (0:E) 1)) *
        d ^ (finrank ℝ E + 1) ≤ 2 * D * ∫ y, |φ y - v y| ∂atlasMeasure μ W := by
  obtain ⟨t,ht⟩ := hwit
  have hv0 : v t ≤ 0 := by
    rw [← hv.2.1]
    exact le_csSup (isCompact_range v.continuous).bddAbove (mem_range_self _)
  have hd' : d ≤ K₀ := by linarith only [hφlo t,hv0,ht]
  let ε := d/(2*(K₀+a+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hc : Continuous (fun y ↦ φ y - (1-ε)*v y) :=
    φ.continuous.sub (continuous_const.mul v.continuous)
  obtain ⟨q,_,hmin⟩ := isCompact_univ.exists_isMinOn ⟨t,mem_univ _⟩ hc.continuousOn
  have hq : φ q - (1-ε) * v q ≤ -d := by
    refine (hmin (mem_univ t)).trans ?_
    linarith only [ht,mul_nonpos_of_nonneg_of_nonpos hε.le hv0]
  obtain ⟨⟨p,R⟩,hP,hR,hchart⟩ := hcover q
  have habp := relative_chart_contact μ hchart hφ hv hF ha hD.le hK hvlo hd hd'
    (fun y ↦ hmin (mem_univ y)) hq
  have hi := atlas_integral μ hP ⟨hchart.2.1,hchart.2.2.1⟩ hchart.2.2.2.1 hρ hR
    (φ.continuous.sub v.continuous).abs (fun _ ↦ abs_nonneg _)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left habp (pow_nonneg hρ.le _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi (by positivity)



omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
private theorem norm_witness (φ v : C(M,ℝ)) :
    (∃ y, v y - φ y = ‖φ-v‖) ∨ (∃ y, φ y - v y = ‖φ-v‖) := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (φ-v).continuous.norm.continuousOn
  have he : ‖φ t - v t‖ = ‖φ-v‖ :=
    le_antisymm ((φ-v).norm_coe_le_norm t)
      (((φ-v).norm_le (norm_nonneg _)).mpr (fun y ↦ ht (mem_univ y)))
  rw [Real.norm_eq_abs] at he
  rcases le_total (φ t) (v t) with h|h
  · exact Or.inl ⟨t,by rwa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at he⟩
  · exact Or.inr ⟨t,by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at he⟩

/-- Compact relative ABP estimate in a fixed finite atlas. Both right
hand sides and both constants may differ. No derivative bound on either
right hand side and no matrix or contact determinant bound are inputs. -/
theorem relative_abp (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K K₀ : ℝ) (hK : 0 ≤ K₀) :
    ∃ (W : List (M × ℝ)) (C : ℝ), 0 < C ∧ (∀ P ∈ W, validPatch E P) ∧
      (∀ q, ∃ P ∈ W, q ∈ (chartAt E P.1).source ∧
        chartAt E P.1 q ∈ closedBall (chartAt E P.1 P.1) P.2) ∧
      ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
        solution n hw hχ φ F b → solution n hw hχ v G c →
        (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
        (∀ y, -K₀ ≤ φ y) → (∀ y, -K₀ ≤ v y) →
        ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂atlasMeasure μ W := by
  obtain ⟨U,a,D,r,ha,hD,hr,hU,hcover⟩ := uniform_charts hd hJ hw hχ K
  let m := finrank ℝ E
  let H := r ^ m * ((a / (4 * (K₀+a+1))) ^ m * μ.real (ball (0:E) 1))
  have hvol : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have hH : 0 < H := by unfold H; positivity
  refine ⟨U,2*D/H,by positivity,hU,?_,?_⟩
  · intro q
    obtain ⟨P,hP,_,h⟩ := hcover q
    exact ⟨P,hP,h.1,h.2.2.2.1⟩
  intro φ v F G b c hφ hv hF hG hφlo hvlo
  rw [← hd, div_mul_eq_mul_div, le_div_iff₀ hH, mul_comm _ H]
  by_cases he : ‖φ-v‖ = 0
  · rw [he, zero_pow (by omega : finrank ℝ E + 1 ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ ↦ abs_nonneg _))
  have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  rcases norm_witness φ v with h|h
  · exact one_sided_integral μ ha hD hr hcover hφ hv hF hK hφlo hvlo hpos h
  · have hh := one_sided_integral μ ha hD hr hcover hv hφ hG hK hvlo hφlo hpos h
    simp_rw [abs_sub_comm (v _) (φ _)] at hh
    exact hh

end MAKH.Abp
