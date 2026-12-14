module
public import MAKH.ViscDefect

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix TauCeti.PDE
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron
variable {d : Type*} [Fintype d] [DecidableEq d] {l L k R S M : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {x : EuclideanSpace ℝ d} {f : EuclideanSpace ℝ d → ℝ}

variable [Nonempty d]

omit [DecidableEq d] [Nonempty d] in
theorem avg_interior {t : ℝ} (ht : 0 < t) (hs : t < S-R) {y : E} (hy : y ∈ closedBall x R)
    {z : E} (hz : ‖z‖ < 1) : y - t • z ∈ closedBall x S := by
  have h := dist_triangle (y-t • z) y x
  rw [dist_eq_norm (y-t • z) y,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht] at h
  exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hy,mul_lt_of_lt_one_right ht hz])

omit [DecidableEq d] [Nonempty d] in
theorem avg_Lp (hf : Continuous f) (x : E) (R M : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t => eLpNorm (fun y => M - avg volume f t y)
      (ENNReal.ofReal p) (volume.restrict (ball x R))) (𝓝[>] 0)
      (𝓝 (eLpNorm (fun y => M - f y) (ENNReal.ofReal p) (volume.restrict (ball x R)))) := by
  have : IsFiniteMeasure (volume.restrict (ball x R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨B,hB⟩ := (isCompact_closedBall x (R+1)).exists_bound_of_continuousOn hf.continuousOn
  refine bounded_eLp (C:=|M|+B) (by positivity) (by finiteness)
    (continuous_const.sub hf).aestronglyMeasurable ?_ ?_
    (Eventually.of_forall fun y => tendsto_const_nhds.sub (avg_limit volume hf y))
  · filter_upwards [self_mem_nhdsWithin] with t ht using
      (continuous_const.sub (avg_smooth volume hf ht).continuous).measurable
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < R+1-R by linarith)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have h (z : E) (hz : ‖z‖ < 1) : |f (y-t • z)| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact hB _ (avg_interior ht.1 ht.2 (ball_subset_closedBall hy) hz)
    have h1 := avg_mono (μ:=volume) (x:=y) (r:=t) (continuous_const (y:=-B)) hf
      (fun z hz => (abs_le.mp (h z hz)).1)
    have h2 := avg_mono (μ:=volume) (x:=y) (r:=t) hf (continuous_const (y:=B))
      (fun z hz => (abs_le.mp (h z hz)).2)
    rw [avg_const] at h1 h2
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_le.mpr ⟨h1,h2⟩))

/-- No dependence on a semiconvexity constant or bounds for the derivatives. -/
theorem semi_harnack (hl : 0 < l) (hL : l ≤ L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {f : E → ℝ} {k : ℝ}, Continuous f → ConvexOn ℝ univ (fun y => f y + k * ‖y‖^2) →
    ∀ {x : E} {R S M : ℝ}, R < S → (∀ y ∈ closedBall x S, f y ≤ M) →
    (∀ y ∈ ball x R, UpperAt e l L f y) →
    ∀ y ∈ ball x (R / 4),
      eLpNorm (fun z => M - f z) (ENNReal.ofReal p)
        (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p)) * ENNReal.ofReal (M - f y) := by
  obtain ⟨p,C,hp,hC,hw⟩ := exists_eLpNorm_le_mul_rpow_mul_add_eLpNorm_posPart
    (ι:=d) (div_pos (hl.trans_le hL) hl)
  refine ⟨p,C,hp,hC,?_⟩
  intro f k hf h x R S M hR hm hu y hy
  have ha := (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x:=M)).sub (avg_limit volume hf y))
  have hb := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (R/l)) (defect_limit hl hL hf h hu)
    (Or.inr ENNReal.ofReal_ne_top)
  have hlim := ENNReal.Tendsto.const_mul
    (a:=ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p))) (ha.add hb)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero,add_zero] at hlim
  refine le_of_tendsto_of_tendsto (avg_Lp hf x _ M hp) hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hR)] with t ht
  let w := fun z => M - avg volume f t z
  have hc : ContDiff ℝ 2 w := contDiff_const.sub ((avg_smooth volume hf ht.1).of_le (by simp))
  obtain ⟨a,hA,he⟩ := defect_field hl hL hf ht.1 M (ball x R)
  have hn (z) (hz : z ∈ closedBall x R) : 0 ≤ w z := by
    have H := avg_mono (μ:=volume) (x:=z) (r:=t) hf (continuous_const (y:=M))
      (fun b hb => hm _ (avg_interior ht.1 ht.2 hz hb))
    rw [avg_const] at H
    exact sub_nonneg.mpr H
  exact hw hA (by rw [div_mul_cancel₀ _ hl.ne']) hc.continuous.continuousOn hc.contDiffOn hn he y hy

end MAKH.Regularize
