module
public import MAKH.ViscSample
public import MAKH.EKReduction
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

variable [Nonempty d] {N : ℕ} {v : Fin N → EuclideanSpace ℝ d}
  {G : Matrix d d ℝ → ℝ} {u : EuclideanSpace ℝ d → ℝ} {A K ε : ℝ}
  {U : ℕ → EuclideanSpace ℝ d → ℝ}

local notation "Hess" => E →L[ℝ] E →L[ℝ] ℝ


omit [Nonempty d] in
theorem zoom_point (hG : UnitOperator l L G) (hc : ContinuousOn u (ball 0 1))
    (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) (hx : x ∈ ball (0:E) 1) :
    ∃ (F : Matrix d d ℝ → ℝ) (w : E → ℝ), UnitOperator l L F ∧
      ContinuousOn w (ball 0 1) ∧ IsSubsolution e F w ∧ IsSupersolution e F w ∧
      (∀ y ∈ ball (0:E) 1, |w y| ≤ 1) ∧
      (ContDiffAt ℝ 2 w 0 → ContDiffAt ℝ 2 u x) := by
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  obtain ⟨D,hD⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hc.mono hi)
  let b := |D|+1
  have hb : 0 < b := by unfold b;positivity
  have h0 : ∀ z : E, hessian e (fun _ => (0:ℝ)) z = 0 := by
    intro z
    ext
    simp [hessian]
  have hbound : ∀ y ∈ ball x r, |u y - 0| ≤ b := by
    intro y hy
    rw [sub_zero,← Real.norm_eq_abs]
    exact (hD y (ball_subset_closedBall hy)).trans ((le_abs_self D).trans (le_add_of_nonneg_right one_pos.le))
  let w := fun y : E => (u (x+r • y) - 0) / b
  obtain ⟨hw,hws,hwt,hb'⟩ := zoom_solution hc hs ht contDiff_const h0 hG.1 hr hb
    (ball_subset_closedBall.trans hi) hbound
  refine ⟨_,w,rescale_operator hG 0 (div_pos hb (sq_pos_of_pos hr)),hw,hws,hwt,hb',?_⟩
  intro h
  let T := fun y : E => r⁻¹ • (y-x)
  have H : ContDiffAt ℝ 2 w (T x) := by simpa [T]
  have he : u = fun y => (w ∘ T) y * b := by
    ext y
    simp only [w,T,Function.comp_apply,smul_inv_smul₀ hr.ne',add_sub_cancel,sub_zero,
      div_mul_cancel₀ _ hb.ne']
  rw [he]
  exact (H.comp x (by unfold T;fun_prop)).mul contDiffAt_const

/- A compactness criterion for the local transfer of directional bounds. -/
omit [Nonempty d] [DecidableEq d] in
theorem cauchy_of_centres (hA : 0 < A) {D : ℝ} (hD : 0 < D)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (B : Hess) (r : ℝ), 0 < r ∧
      ∃ n₀ : ℕ, ∀ y ∈ ball x r, ∀ n ≥ n₀, ‖Jet.d2 (U n) y - B‖ ≤ A * (D*ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ n₀ : ℕ, ∀ y ∈ ball x r,
      ∀ m ≥ n₀, ∀ n ≥ n₀, ‖Jet.d2 (U m) y - Jet.d2 (U n) y‖ ≤ ε := by
  intro ε hε
  let a := ε / (2*A*D)
  obtain ⟨B,r,hr,n₀,hn⟩ := h a (by unfold a;positivity)
  refine ⟨r,hr,n₀,?_⟩
  intro y hy m hm n hn'
  have he : 2*A*D*a = ε := mul_div_cancel₀ _ (by positivity)
  calc
    _ ≤ ‖Jet.d2 (U m) y - B‖ + ‖Jet.d2 (U n) y - B‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (Jet.d2 (U m) y - B) (Jet.d2 (U n) y - B)
    _ ≤ ε := by linarith [hn y hy m hm,hn y hy n hn']

end MAKH.Regularize
