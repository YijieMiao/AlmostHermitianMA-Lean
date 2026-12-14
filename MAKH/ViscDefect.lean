module
public import MAKH.ViscSemiconvex
public import MAKH.ViscSupport
public import MAKH.ViscConvergence
public import MAKH.FrozenChainHarnack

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


def defect (l L : ℝ) (f : E → ℝ) (t : ℝ) (y : E) :=
  -upper l L (hessian e (avg volume f t) y)

theorem defect_field (hl : 0 < l) (hL : l ≤ L) (hf : Continuous f) {t : ℝ}
    (ht : 0 < t) (M : ℝ) (W : Set E) :
    let w := fun y => M - avg volume f t y
    ∃ a : E → Matrix d d ℝ, UniformlyEllipticOn W a l L ∧
      ∀ y ∈ W, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ defect l L f t y := by
  intro w
  let g := avg volume f t
  have hg : ContDiff ℝ 2 g := (avg_smooth volume hf ht).of_le (by simp)
  choose a ha hb using fun y => upper_eq hl hL (hessian e g y)
  refine ⟨a,uniformlyEllipticOn_iff.mpr ⟨hl,hL,fun y _ =>
    sandwich_bilinear hl hL (ha y).1 (ha y).2⟩,?_⟩
  intro y _
  have he : hessian e w y = -hessian e g y := by
    change hessian e ((fun _ => M)-g) y = _
    rw [hessian_sub _ contDiffAt_const hg.contDiffAt]
    simp [hessian]
    rfl
  unfold defect
  rw [hb y,← trace_neg,← mul_neg,← he]
  have hw : ContDiffAt ℝ 2 w y := contDiffAt_const.sub hg.contDiffAt
  change _ ≤ ∑ i, (a y * hessian e w y) i i
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = _ * fderiv ℝ (fderiv ℝ w) y (e j) (e i)
    rw [hw.isSymmSndFDerivAt (by simp) (e j) (e i)]
    simp)

theorem defect_limit [Nonempty d] (hl : 0 < l) (hL : l ≤ L) (hf : Continuous f)
    (h : ConvexOn ℝ univ (fun y => f y + k * ‖y‖^2))
    (hu : ∀ y ∈ ball x R, UpperAt e l L f y) :
    Tendsto (fun t => eLpNorm (fun y => (defect l L f t y)⁺) (Fintype.card d)
      (volume.restrict (ball x R))) (𝓝[>] 0) (𝓝 0) := by
  let μ : Measure E := volume.restrict (ball x R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  rw [← eLpNorm_zero (μ:=μ) (p:=↑(Fintype.card d)) (ε:=ℝ)]
  refine bounded_eLp (C:=max (l*(2*k*Fintype.card d)) 0) (by positivity)
    (by finiteness) aestronglyMeasurable_zero ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hg : ContDiff ℝ 2 (avg volume f t) := (avg_smooth volume hf ht).of_le (by simp)
    have hh : Continuous (hessian e (avg volume f t)) :=
      continuous_iff_continuousAt.mpr fun _ => continuousAt_hessian _ hg.contDiffAt
    exact (((upper_continuous hl hL).comp hh).neg.max continuous_const).measurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine Eventually.of_forall fun y => ?_
    rw [abs_of_nonneg (posPart_nonneg _)]
    refine max_le_max ?_ le_rfl
    have hd := upper_ge hl hL (slope_mem d hL) (hessian e (avg volume f t) y)
    rw [smul_mul_assoc,one_mul,trace_smul,smul_eq_mul] at hd
    have hb := mul_le_mul_of_nonneg_left (avg_trace e volume hf h ht y) hl.le
    unfold defect
    linarith
  · filter_upwards [ae_restrict_of_ae (ae_contraction volume e hf hL h),
      ae_restrict_mem measurableSet_ball] with y hy hy'
    obtain ⟨A,a,ha,hb,hc,H⟩ := hy (hu y hy')
    have H' := H.neg.max (tendsto_const_nhds (x:=(0:ℝ)))
    rw [max_eq_right (neg_nonpos.mpr hc)] at H'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H'
      (fun t => posPart_nonneg _) (fun t => max_le_max (neg_le_neg (upper_ge hl hL
        (A:=A) ⟨ha,hb⟩ _)) le_rfl)

end MAKH.Regularize
