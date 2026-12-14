module

public import MAKH.TraceBootstrapPower

@[expose] public section

noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal
namespace MAKH.TraceBootstrap
open MAKH.Frozen

variable {V d ι : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι] [DecidableEq ι]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

/-- C¹ control on a compact convex ball. -/
theorem controlled_one {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : V} {r : ℝ} {g : V → Z} (hg : ∀ x ∈ closedBall p r, ContDiffAt ℝ 1 g x) :
    ∃ C : ℝ, 0 < C ∧ Controlled g (closedBall p r) C := by
  have hf : ContDiffOn ℝ 1 g (closedBall p r) := fun z hz ↦ (hg z hz).contDiffWithinAt
  obtain ⟨L,hL⟩ := hf.exists_lipschitzOnWith (by simp) (convex_closedBall p r)
    (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B (L+1),lt_max_of_lt_right (by positivity),fun y hy => (hB y hy).trans
    (le_max_left _ _),?_⟩
  intro y hy z hz
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul y hy z hz).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) dist_nonneg)

variable {n : ℕ}
local notation "κ₀" => Fin n
/-- Interior gain for a single C² solution of a Hermitian matrix equation.
All coefficient and ellipticity constants are extracted on the given ball. -/
theorem holder_ma (e : OrthonormalBasis d ℝ V)
    {p : V} {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (hη₁ : η ≤ 1)
    (u f : V → ℝ) (E : V → Matrix κ₀ κ₀ ℂ) (W : V → Matrix d κ₀ ℂ)
    (hu : ∀ x ∈ closedBall p r, ContDiffAt ℝ 2 u x)
    (hf : ∀ x ∈ closedBall p r, ContDiffAt ℝ 1 f x)
    (he : ∀ x ∈ closedBall p r, ContDiffAt ℝ 1 E x)
    (hW : ∀ x ∈ closedBall p r, ContDiffAt ℝ 1 W x)
    (hw : ∀ x ∈ closedBall p r, (gram (W x)).map Complex.ofReal ∈ window d η)
    (heq : ∀ x ∈ closedBall p r,
      let A := E x + project (W x) (hessian e u x)
      A.PosDef ∧ A.det.re = Real.exp (f x)) :
    ∃ α D : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith D α (Jet.d2 u) (ball p (r/2)) := by
  let Q := closedBall p r
  let N := hessian e u
  let A := fun x ↦ E x + project (W x) (N x)
  obtain ⟨F,hF,hf'⟩ := controlled_one hf
  obtain ⟨B,hB,he'⟩ := controlled_one he
  obtain ⟨R,hR,hW'⟩ := controlled_one hW
  obtain ⟨P,hP,hproj⟩ := controlled_projection hR hW'
  obtain ⟨U,_,hu'⟩ := controlled_one (p:=p) (r:=r) (g:=u) (fun z hz ↦ (hu z hz).of_le (by norm_num))
  obtain ⟨K,_,hg⟩ := controlled_one (p:=p) (r:=r) (g:=fderiv ℝ u)
    (fun z hz ↦ (hu z hz).fderiv_right (m:=1) le_rfl)
  have hc : ContinuousOn (Jet.d2 u) Q := fun z hz ↦
    (((hu z hz).fderiv_right (m:=1) le_rfl).fderiv_right
      (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨H,hH⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn (f:=Jet.d2 u) hc
  have hn : 0 ≤ H := (norm_nonneg _).trans (hH p (mem_closedBall_self hr.le))
  let M := Sharp.coordCost d * H
  have hm : 0 ≤ M := mul_nonneg (Sharp.coordCost_nonneg _) hn
  have hN (x) (hx : x ∈ Q) : ‖N x‖ ≤ M :=
    (matrix_bound e u x).trans (mul_le_mul_of_nonneg_left (hH _ hx) (Sharp.coordCost_nonneg _))
  let T := 1 + (Fintype.card κ₀ : ℝ) * (B + P*M)
  have hT : 0 < T := by unfold T; positivity
  have hA (x) (hx : x ∈ Q) : (A x).PosDef ∧ Real.exp (-F) ≤ (A x).det.re ∧
      (A x).trace.re ≤ T := by
    refine ⟨(heq x hx).1,?_,?_⟩
    · rw [show (A x).det.re = Real.exp (f x) from (heq x hx).2,Real.exp_le_exp]
      exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hf'.1 x hx : |f x| ≤ F)).1
    have hdiag (i : κ₀) : (A x i i).re ≤ ‖A x‖ := by
      apply (Complex.re_le_norm _).trans
      let v : EuclideanSpace ℂ κ₀ := EuclideanSpace.single i 1
      have h := (PiLp.norm_apply_le _ i).trans ((A x).l2_opNorm_mulVec v)
      simpa [v, EuclideanSpace.single, Matrix.mulVec_single] using h
    have ht : (A x).trace.re ≤ Fintype.card κ₀ * ‖A x‖ := by
      simpa [Matrix.trace, Complex.re_sum] using Finset.sum_le_sum (s:=Finset.univ)
        (fun i _ ↦ hdiag i)
    exact ht.trans ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (he'.1 x hx)
      (((project (W x)).le_opNorm _).trans (mul_le_mul (hproj.1 x hx) (hN x hx)
        (norm_nonneg _) hP.le)))) (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
  let C := F+B+P+M
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨κ,J,hκ,hκ₁,hJ,hdef⟩ := frozen_defect (X:=V) (M:=V) (ι:=κ₀) (d:=d)
    (Real.exp_pos (-F)) hT hC
  let s := min (r/2) 1
  have hs : 0 < s := by unfold s; positivity
  have hsub (x) (hx : x ∈ ball p (r/2)) (z) (hz : z ∈ closedBall x s) : z ∈ Q := by
    apply mem_closedBall.mpr
    linarith only [mem_ball.mp hx,mem_closedBall.mp hz,dist_triangle z x p,
      show s ≤ r/2 from min_le_left _ _]
  have h₀ (x) (hx : x ∈ ball p (r/2)) := hsub x hx x (mem_closedBall_self hs.le)
  have h₁ (x) (hx : x ∈ ball p (r/2)) (z) (hz : z ∈ ball x s) :=
    hsub x hx z (ball_subset_closedBall hz)
  refine holder_from_residual e hκ hκ₁.le hη hη₁ hs (min_le_right _ _) hJ.le isOpen_ball
    (K:=K) (U:=U) (B:=(F + Fintype.card κ₀ * κ⁻¹ * (B+‖(1:Matrix κ₀ κ₀ ℂ)‖)) /
      (Fintype.card d * (κ * (η/2)))) u f E W (fun x hx ↦ hw x (h₀ x hx)) ?_
    (fun x hx z hz ↦ (hu z (hsub x hx z hz)).continuousAt.continuousWithinAt)
    (fun x hx z hz ↦ hu _ (h₁ x hx z hz)) (fun x hx z hz ↦ by
      simpa only [Real.norm_eq_abs] using hu'.1 z (h₁ x hx z hz))
    (fun x hx z hz ↦ hg.1 z (h₁ x hx z hz)) ?_
  · intro x hx
    have hfx : |f x| ≤ F := by simpa only [Real.norm_eq_abs] using hf'.1 _ (h₀ x hx)
    exact div_le_div_of_nonneg_right (add_le_add hfx (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add_left (he'.1 _ (h₀ x hx)) _)) (by positivity)))
      (by positivity)
  intro x hx t ht hts z hz
  have hq (y) (hy : y ∈ ball x t) := h₁ x hx y (ball_subset_ball hts hy)
  have hb := hdef x t 0 t 1 0 id (fun _ ↦ 0) (fun x ↦ -f x) (fun _ ↦ 0) E W N
    ht le_rfl (by simp) (monotoneOn_const) (by intros; simp)
    (fun y hy ↦ by simpa using (mem_ball.mp hy).le)
    (fun y hy ↦ by
      rw [neg_sub_neg,abs_sub_comm,← Real.norm_eq_abs]
      exact (hf'.mono (by unfold C; linarith only [hF,hB,hP,hm] : F ≤ C)).2 y (hq y hy) x (h₀ x hx))
    (fun y hy ↦ by
      rw [add_zero,mul_one]
      exact (he'.mono (by unfold C; linarith only [hF,hB,hP,hm] : B ≤ C)).2 y (hq y hy) x (h₀ x hx))
    (fun y hy ↦ (hproj.mono (by unfold C; linarith only [hF,hB,hP,hm] : P ≤ C)).2 y (hq y hy) x (h₀ x hx))
    (fun y hy ↦ by simpa using (hN y (hq y hy)).trans (show M ≤ C by unfold C; linarith only [hF,hB,hP,hm]))
    (fun y hy ↦ hA y (hq y hy)) (fun y hy ↦ by simpa using (heq y (hq y hy)).2)
  have hlog : Real.log (A x).det.re = f x := by rw [show (A x).det.re = Real.exp (f x)
    from (heq x (h₀ x hx)).2,Real.log_exp]
  have h := hb.1 z hz
  change |op κ (E x) (W x) (N z) - Real.log (A x).det.re| ≤ _ at h
  simpa only [hlog,add_zero,mul_one,zero_add] using h

end MAKH.TraceBootstrap
