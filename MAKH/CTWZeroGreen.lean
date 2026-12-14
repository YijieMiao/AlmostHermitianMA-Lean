module

public import MAKH.CTWZero
public import MAKH.CTWKernel

@[expose] public section

/-!
# The integral bound in CTW Proposition 2.3

Separate the geometric trace calculation, the shift of the Green function
and the integral comparison. The measure below is the normalized volume of
the conformal metric. The existence of the conformal factor and of the
Green kernel is a separate analytic problem.
-/

noncomputable section

namespace MAKH.CTW
open MAKH.AH MAKH.Intrinsic MAKH.Chart Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {u f : M → ℝ}

/-- The canonical Laplacian defined by exterior variation is at least
−n for every admissible potential, without using the equation. -/
theorem canonical_lower (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (he : Canonical n hw u f)
    (hu : ∀ p X, X ≠ 0 → 0 < potentialForm u (inFrame J) (atCenter ωg) p X
      (inFrame J p (chartAt E p p) X)) (p : M) :
    -(n : ℝ) ≤ f p := by
  have hj : ∀ X, inFrame J p (chartAt E p p) (inFrame J p (chartAt E p p) X) = -X :=
    frame_square hJ p (mem_extChartAt_target p)
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj (atCenter ωg p) (center_skew hw p)
    (center_type hw p) (center_positive hw p)
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T)
    (frameJ_orthogonal _ hj _ (center_skew hw p) T hT) hd
  have ht := (logVariation_iff_trace _ hj (atCenter ωg p) _ (center_skew hw p)
    (center_type hw p) (center_positive hw p) _ (direction_type _ hj) T hT e hb _).mp (he p)
  rw [ht]
  have hsum : ∑ _ : Fin n, (-1 : ℝ) = -(n : ℝ) := by simp
  refine hsum.ge.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hn : T (e (.inl i)) ≠ 0 := fun h ↦ e.orthonormal.ne_zero _
    (T.injective (h.trans (map_zero T).symm))
  have hh := hu p _ hn
  rw [potentialForm_apply,hT,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow] at hh
  rw [direction_apply]
  linarith only [hh]

section Integral

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

/-- The Green kernel is allowed to have either sign. The weighted
zero-integral identity is exactly what makes a constant shift harmless.
The average in the Green representation uses normalized volume. -/
theorem green_integral_bound {v D G : X → ℝ} {a b L : ℝ}
    (hL : 0 ≤ L) (hl : ∀ᵐ y ∂ν, -L ≤ D y)
    (hg : ∀ᵐ y ∂ν, -a ≤ G y) (hi : Integrable G ν)
    (hb : (∫ y, |G y| ∂ν) ≤ b)
    (hd : Integrable D ν) (hp : Integrable (fun y ↦ D y * G y) ν)
    (hz : (∫ y, D y ∂ν) = 0)
    (hv : ∀ y, v y ≤ 0) (he : 0 = (∫ y, v y ∂ν) - ∫ y, D y * G y ∂ν) :
    (∫ y, |v y| ∂ν) ≤ L * (b + a) := by
  have hpos : ∀ᵐ y ∂ν, -L * (G y + a) ≤ D y * G y + D y * a := by
    filter_upwards [hl,hg] with y hy hy'
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right hy (by linarith)
  have hga : Integrable (fun y ↦ G y + a) ν := hi.add (integrable_const a)
  have hpi : Integrable (fun y ↦ D y * G y + D y * a) ν := hp.add (hd.mul_const a)
  have h := integral_mono_ae (hga.const_mul (-L)) hpi hpos
  rw [integral_const_mul,integral_add hi (integrable_const _),
    integral_add hp (hd.mul_const _),integral_mul_const,hz,zero_mul,add_zero,
    integral_const,probReal_univ,one_smul] at h
  have hgb : (∫ y, G y ∂ν) ≤ b := (integral_mono hi hi.abs (fun _ ↦ le_abs_self _)).trans hb
  simp_rw [fun y ↦ abs_of_nonpos (hv y)]
  rw [integral_neg]
  linarith only [he,h,mul_le_mul_of_nonneg_left hgb hL]

end Integral

variable [MeasurableSpace M] {ν : Measure M} [IsProbabilityMeasure ν] {w : M → ℝ}

/-- The two inputs from linear theory in CTW §2. The first identity
expresses the vanishing integral of the canonical Laplacian in the
conformal metric. The second identity is Green representation. They are
required for arbitrary C² functions independently of the MA equation. -/
def GreenRepresentation (n : ℕ) (hw : IsPositiveForm J ωg) (ν : Measure M)
    (w : M → ℝ) (G : M → M → ℝ) : Prop :=
  ∀ (v f : M → ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 v → Canonical n hw v f →
    let D := fun y ↦ Real.exp (-w y) * f y
    Integrable D ν ∧ (∫ y, D y ∂ν) = 0 ∧
    ∀ x, Integrable (fun y ↦ D y * G x y) ν ∧
      v x = (∫ y, v y ∂ν) - ∫ y, D y * G x y ∂ν

/-- CTW Proposition 2.3 under the stated linear-theory inputs. The
constant is chosen before the potential and there is no condition on
any determinant or right-hand side. -/
theorem l1_of_green [CompactSpace M] [Nonempty M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hc : Continuous w) {G : M → M → ℝ}
    (hg : GreenRepresentation n hw ν w G) {A B : ℝ}
    (hi : ∀ x, Integrable (G x) ν) (ha : ∀ x, ∀ᵐ y ∂ν, -A ≤ G x y)
    (hb : ∀ x, (∫ y, |G x y| ∂ν) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 v →
      sSup (range v) = 0 →
      (∀ p X, X ≠ 0 → 0 < potentialForm v (inFrame J) (atCenter ωg) p X
        (inFrame J p (chartAt E p p) X)) → (∫ x, |v x| ∂ν) ≤ C := by
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image (Real.continuous_exp.comp hc.neg).continuousOn
  have hw' (x : M) : Real.exp (-w x) ≤ K := hK ⟨x,mem_univ _,rfl⟩
  have hK' := (Real.exp_pos _).trans_le (hw' (Classical.arbitrary M))
  refine ⟨max 1 ((K*n)*(B+A)),lt_max_of_lt_left one_pos,?_⟩
  intro v hv hn hp
  obtain ⟨f,hf⟩ := (exists_unique_canonical hd hJ hw v).exists
  have hl (y : M) : -(K*n) ≤ Real.exp (-w y) * f y := by
    have hfy := canonical_lower hd hJ hf hp y
    rw [← mul_neg]
    exact (mul_le_mul_of_nonpos_right (hw' y) (by simp : -(n:ℝ) ≤ 0)).trans
      (mul_le_mul_of_nonneg_left hfy (Real.exp_pos _).le)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuous.continuousOn
  have ht : IsGreatest (range v) (v x) :=
    ⟨mem_range_self _,by rintro _ ⟨y,rfl⟩; exact hx (mem_univ y)⟩
  have heq := ht.csSup_eq.symm.trans hn
  have hnon (y : M) : v y ≤ 0 := (ht.2 (mem_range_self y)).trans_eq heq
  obtain ⟨hd',hz,hrepr⟩ := hg v f hv hf
  have he := heq.symm.trans (hrepr x).2
  exact (green_integral_bound (by positivity : 0 ≤ K*n) (ae_of_all ν hl) (ha x)
    (hi x) (hb x) hd' (hrepr x).1 hz hnon he).trans (le_max_right _ _)

end MAKH.CTW
