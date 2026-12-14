module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! A local L¹ Poincaré bound by averaging over half-segments.
The Jacobian stays bounded on each half with its endpoint as variable. -/

noncomputable section
namespace MAKH.Abp

open Module Metric MeasureTheory Set Filter
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {z : E} {r : ℝ} {u : E → ℝ}

private def linePoint (x y : E) (t : ℝ) := (1-t) • x + t • y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem linePoint_mem {x y : E} (hx : x ∈ closedBall z r)
    (hy : y ∈ closedBall z r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    linePoint x y t ∈ closedBall z r :=
  convex_closedBall z r hx hy (by linarith [ht.2]) ht.1 (by ring)

private theorem spatial_bound {g : E → ℝ} (hgi : IntegrableOn g (closedBall z r) μ)
    (hg : ∀ x, 0 ≤ g x) {y : E} (hy : y ∈ closedBall z r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (∫ x in closedBall z r, g (linePoint x y t) ∂μ) ≤
      2 ^ finrank ℝ E * ∫ x in closedBall z r, g x ∂μ := by
  have h : 0 < 1-t := by linarith [ht.2]
  have he : MeasurableEmbedding (fun x : E => x + t • y) :=
    (MeasurableEquiv.addRight (t • y)).measurableEmbedding
  have hs : (fun x : E => x + t • y) '' ((1-t) • closedBall z r) ⊆ closedBall z r := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact linePoint_mem hx hy ht
  simp only [linePoint]
  rw [Measure.setIntegral_comp_smul_of_pos μ (fun w => g (w + t • y)) _ h,
    ← (measurePreserving_add_right μ (t • y)).setIntegral_image_emb he, smul_eq_mul]
  have hi : (1-t)⁻¹ ≤ (2:ℝ) := by rw [inv_le_iff_one_le_mul₀ h]; linarith [ht.2]
  rw [← inv_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi _)
    (setIntegral_mono_set hgi (.of_forall hg) (.of_forall hs))
    (integral_nonneg hg) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem half_segment
    (hu : ∀ x ∈ closedBall z r, ContDiffAt ℝ 1 u x)
    {x y : E} (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    |u x - u (linePoint x y (1/2))| ≤ 2*r *
      ∫ t in Icc (0:ℝ) (1/2), ‖fderiv ℝ u (linePoint x y t)‖ := by
  have hp (t : ℝ) : linePoint x y t = x + t • (y - x) := by
    unfold linePoint
    module
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :=
    hu _ (linePoint_mem hx hy ht)
  have hl : Continuous (linePoint x y) := by unfold linePoint; fun_prop
  have hfd : Differentiable ℝ (linePoint x y) := by unfold linePoint; fun_prop
  let B := fun t : ℝ => 2*r * ‖fderiv ℝ u (linePoint x y t)‖
  let F := fun t : ℝ => u (linePoint x y t)
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : DifferentiableAt ℝ F t :=
    (hd t ht).differentiableAt_one.comp t (hfd t)
  have hi : ContinuousOn B (Icc (0:ℝ) (1/2)) := fun t ht =>
    (continuousAt_const.mul (((hd t ht).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (hl.continuousAt (x := t))).norm).continuousWithinAt
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) : ‖deriv F t‖ ≤ B t := by
    have hd' := (hd t (Ioo_subset_Icc_self ht)).differentiableAt_one
    have hh : ‖y-x‖ ≤ 2*r := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y x z, mem_closedBall.mp hx, mem_closedBall.mp hy]
    simp only [F,B,hp] at hd' ⊢
    rw [hd'.deriv_comp_add_smul,mul_comm]
    exact ((fderiv ℝ u _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  have ht : (0:ℝ) ≤ 1/2 := by norm_num
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le (f := F) (B := B) ht
    (fun t h => (hf t h).continuousAt.continuousWithinAt)
    (fun t h => (hf t (Ioo_subset_Icc_self h)).differentiableWithinAt)
    (.of_forall he) (hi.intervalIntegrable_of_Icc ht)
  have h0 : F 0 = u x := by simp [F,linePoint]
  rw [h0, norm_sub_rev, Real.norm_eq_abs, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc] at h
  simpa only [B,integral_const_mul] using h

private def halfDiff (u : E → ℝ) (x y : E) := |u x - u (linePoint x y (1/2))|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem halfDiff_cont (hu : ∀ x ∈ closedBall z r, ContDiffAt ℝ 1 u x) :
    ContinuousOn (Function.uncurry (halfDiff u)) (closedBall z r ×ˢ closedBall z r) := by
  intro p hp
  have h : linePoint p.1 p.2 (1/2) ∈ closedBall z r :=
    linePoint_mem hp.1 hp.2 (by constructor <;> norm_num)
  have hl : Continuous (fun p : E × E => linePoint p.1 p.2 (1/2)) := by
    unfold linePoint
    fun_prop
  exact (((hu p.1 hp.1).continuousAt.comp continuousAt_fst).sub
    ((hu _ h).continuousAt.comp (f := fun p : E × E => linePoint p.1 p.2 (1/2)) hl.continuousAt)).abs.continuousWithinAt

private theorem averaged_half (hr : 0 < r)
    (hu : ∀ x ∈ closedBall z r, ContDiffAt ℝ 1 u x)
    {y : E} (hy : y ∈ closedBall z r) :
    (∫ x in closedBall z r, halfDiff u x y ∂μ) ≤
      r * 2 ^ finrank ℝ E * ∫ x in closedBall z r, ‖fderiv ℝ u x‖ ∂μ := by
  let s := closedBall z r
  let I := Icc (0:ℝ) (1/2)
  let G := fun x => ‖fderiv ℝ u x‖
  let g := fun x t => G (linePoint x y t)
  have hs : IsCompact s := isCompact_closedBall z r
  have hI : IsCompact I := isCompact_Icc
  have hG (x) (hx : x ∈ s) : ContinuousAt G x :=
    ((hu x hx).fderiv_right (m := 0) (by simp)).continuousAt.norm
  have hGc : ContinuousOn G s := fun x hx => (hG x hx).continuousWithinAt
  have hl : Continuous (fun p : E × ℝ => linePoint p.1 y p.2) := by
    unfold linePoint
    fun_prop
  have hgc : ContinuousOn (Function.uncurry g) (s ×ˢ I) :=
    fun p hp => ((hG _ (linePoint_mem hp.1 hy hp.2)).comp (f := fun p : E × ℝ => linePoint p.1 y p.2) hl.continuousAt).continuousWithinAt
  have hgi : Integrable (Function.uncurry g) ((μ.restrict s).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact hgc.integrableOn_compact (hs.prod hI)
  have hc : ContinuousOn (fun x => halfDiff u x y) s :=
    (halfDiff_cont hu).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx,hy⟩)
  calc
    _ ≤ ∫ x in s, 2*r * (∫ t in I, g x t) ∂μ :=
      setIntegral_mono_on (hc.integrableOn_compact hs) (hgi.integral_prod_left.const_mul _)
        hs.measurableSet fun _ hx => half_segment hu hx hy
    _ = 2*r * ∫ t in I, ∫ x in s, g x t ∂μ := by
      rw [integral_const_mul, integral_integral_swap hgi]
    _ ≤ 2*r * ∫ _t in I, (2:ℝ) ^ finrank ℝ E * ∫ x in s, G x ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact setIntegral_mono_on hgi.integral_prod_right
        (integrableOn_const hI.measure_lt_top.ne) hI.measurableSet
        (fun _ ht => spatial_bound μ (hGc.integrableOn_compact hs)
          (fun _ => norm_nonneg _) hy ht)
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul]
      have hreal : volume.real I = 1/2 := by unfold I; rw [Real.volume_real_Icc]; norm_num
      rw [hreal]
      unfold G s
      ring

/-- An explicit L¹ Poincaré constant, with a comparison level attained inside the ball. -/
theorem local_poincare_explicit (hr : 0 < r)
    (hu : ∀ x ∈ closedBall z r, ContDiffAt ℝ 1 u x) :
    ∃ y ∈ closedBall z r, (∫ x in closedBall z r, |u x-u y| ∂μ) ≤
      (2*r * 2 ^ finrank ℝ E) * ∫ x in closedBall z r, ‖fderiv ℝ u x‖ ∂μ := by
  let s := closedBall z r
  let K := r * 2 ^ finrank ℝ E * ∫ x in s, ‖fderiv ℝ u x‖ ∂μ
  have hs : IsCompact s := isCompact_closedBall z r
  have h0 : μ s ≠ 0 := (measure_closedBall_pos μ z hr).ne'
  have h1 : μ s ≠ ⊤ := hs.measure_lt_top.ne
  have hm : 0 < μ.real s := ENNReal.toReal_pos h0 h1
  have hgi : Integrable (Function.uncurry (halfDiff u)) ((μ.restrict s).prod (μ.restrict s)) := by
    rw [Measure.prod_restrict]
    exact (halfDiff_cont hu).integrableOn_compact (hs.prod hs)
  obtain ⟨y,hy,hy'⟩ := exists_le_setAverage h0 h1
    (show IntegrableOn (fun y => ∫ x in s, halfDiff u y x ∂μ) s μ from hgi.integral_prod_left)
  have hk : (∫ x in s, halfDiff u y x ∂μ) ≤ K := by
    refine hy'.trans ?_
    rw [setAverage_eq,smul_eq_mul, integral_integral_swap hgi,inv_mul_le_iff₀ hm]
    have h := setIntegral_mono_on hgi.integral_prod_right
      (show IntegrableOn (fun _ : E => K) s μ from integrableOn_const h1) hs.measurableSet
      (fun _ hx => averaged_half μ hr hu hx)
    simpa only [setIntegral_const, smul_eq_mul, Function.uncurry_apply_pair] using h
  have ha : IntegrableOn (fun x => halfDiff u x y) s μ :=
    ((halfDiff_cont hu).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx,hy⟩)).integrableOn_compact hs
  have hb : IntegrableOn (fun x => halfDiff u y x) s μ :=
    ((halfDiff_cont hu).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨hy,hx⟩)).integrableOn_compact hs
  have hc : ContinuousOn (fun x => |u x - u y|) s :=
    fun x hx => ((hu x hx).continuousAt.sub continuousAt_const).abs.continuousWithinAt
  refine ⟨y,hy,?_⟩
  calc
    _ ≤ ∫ x in s, halfDiff u x y + halfDiff u y x ∂μ := by
      apply setIntegral_mono_on (hc.integrableOn_compact hs) (ha.add hb) hs.measurableSet
      intro x _
      have he : linePoint y x (1/2) = linePoint x y (1/2) := by unfold linePoint; module
      simp only [halfDiff, he, Pi.add_apply]
      exact (abs_sub_le (u x) (u (linePoint x y (1/2))) (u y)).trans_eq
        (by rw [abs_sub_comm (u y)])
    _ ≤ K + K := by rw [integral_add ha hb]; exact add_le_add (averaged_half μ hr hu hy) hk
    _ = _ := by unfold K s; ring

/-- Local L¹ Poincaré estimate in any finite-dimensional real inner product space. -/
theorem local_poincare (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ,
      (∀ x ∈ closedBall z r, ContDiffAt ℝ 1 u x) →
      ∃ c : ℝ, (∫ x in closedBall z r, |u x-c| ∂μ) ≤
        C * ∫ x in closedBall z r, ‖fderiv ℝ u x‖ ∂μ := by
  refine ⟨2*r * 2 ^ finrank ℝ E, by positivity, fun u hu => ?_⟩
  obtain ⟨y,_,hy⟩ := local_poincare_explicit μ hr hu
  exact ⟨u y,hy⟩

end MAKH.Abp
