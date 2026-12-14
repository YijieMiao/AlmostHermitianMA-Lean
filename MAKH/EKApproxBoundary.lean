module

public import MAKH.EKApprox

@[expose] public section

open Matrix Set Metric Filter Topology
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype d]

/-- Approximate Dirichlet data and approximate satisfaction of the original
equation by solutions of possibly different concave equations. No interior
convergence, estimates on derivatives, or viscosity solution enters this input. -/
def ApproximateDirichlet (e : d → V) (l L l' L' : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
  ∀ w : V → ℝ, ContinuousOn w (closedBall 0 1) →
    (∀ y, ‖y‖ = 1 → |w y| ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∃ (F : Matrix d d ℝ → ℝ) (v : V → ℝ),
      UnitOperator l' L' F ∧ ContinuousOn v (closedBall 0 1) ∧
      (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y ∧
        F (hessian e v y) = 0 ∧ |G (hessian e v y)| ≤ ε) ∧
      (∀ y, ‖y‖ = 1 → |w y-v y| ≤ ε)

variable [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d]

/-- Nonzero residual and boundary errors can both be retained in comparison
of a viscosity solution against a C² function. -/
theorem residual_comparison (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {w v : V → ℝ} (hw : ContinuousOn w (closedBall 0 1))
    (hs : Perron.IsSubsolution e G w) (ht : Perron.IsSupersolution e G w)
    (hv : ContinuousOn v (closedBall 0 1))
    (hd : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    {δ D : ℝ} (hD : 0 ≤ D)
    (hr : ∀ y ∈ ball (0:V) 1, |G (hessian e v y)| ≤ 2 * D * l * Fintype.card d)
    (hb : ∀ y, ‖y‖ = 1 → |w y-v y| ≤ δ)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |w x - v x| ≤ δ + D * (1-‖x‖^2) := by
  have hell := fun P N h => (hG.2.2.2 P N h).1
  have h₁ := Perron.compare_smooth e hl hell hw hs (v := fun z => v z + δ)
    (hv.add continuousOn_const) (fun z hz => (hd z hz).add contDiffAt_const) hD
    (fun z hz => by
      rw [Perron.hessian_translate]
      exact (le_abs_self _).trans (hr z hz))
    (fun z hz => by linarith only [(abs_le.mp (hb z hz)).2]) x hx
  have h₂ := Perron.compare_smooth e hl (Perron.dual_elliptic hell) hw.neg ht.neg
    (v := fun z => (-v) z + δ) (hv.neg.add continuousOn_const)
    (fun z hz => (hd z hz).neg.add contDiffAt_const) hD
    (fun z hz => by
      rw [Perron.hessian_translate,Perron.hessian_neg,neg_neg]
      exact (neg_le_abs _).trans (hr z hz))
    (fun z hz => by
      rw [Pi.neg_apply,Pi.neg_apply]
      linarith only [(abs_le.mp (hb z hz)).1]) x hx
  rw [Pi.neg_apply,Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

/-- Transfer approximate half-scale Dirichlet problems to local classical
approximation. The approximating equation only has to match the original one
at its own Hessians. Spatial rescalings preserve both ellipticity windows. -/
theorem interior_of_approximate_dirichlet (e : OrthonormalBasis d ℝ V)
    {l L l' L' : ℝ} (hl : 0 < l) (ha : ApproximateDirichlet e l L l' L') :
    ClassicalInteriorApprox e l L l' L' := by
  intro G hG u hc hs ht _hu hb ε hε
  let T := fun z : V => (1/2:ℝ) • z
  let w := u ∘ T
  let H := fun M : Matrix d d ℝ => G ((4:ℝ) • M) / 4
  have hH : UnitOperator l L H := by
    simpa only [zero_add,hG.1,sub_zero,H] using
      Perron.rescale_operator hG 0 (by norm_num : (0:ℝ) < 4)
  have hT : MapsTo T (closedBall (0:V) 1) (ball 0 1) := by
    intro z hz
    unfold T
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [mem_closedBall_zero_iff.mp hz]
  have hcw : ContinuousOn w (closedBall 0 1) :=
    hc.comp (continuous_const.smul continuous_id).continuousOn hT
  have hz (z : V) : hessian e (fun _ => 0) z = 0 := by ext; simp [hessian]
  have hws : Perron.IsSubsolution e H w ∧ Perron.IsSupersolution e H w := by
    have h := Perron.zoom_solution hc hs ht (P := fun _ => 0) contDiff_const hz hG.1
      (by norm_num : (0:ℝ) < 1/2) one_pos
      (ball_subset_ball (x := (0:V)) (by norm_num : (1:ℝ)/2 ≤ 1))
      (fun z hz => by
        rw [sub_zero]
        exact hb z (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz))
    simpa only [w,Function.comp_def,T,H,zero_add,sub_zero,div_one,hG.1,
      show (1:ℝ)/(1/2)^2 = 4 by norm_num] using And.intro h.2.1 h.2.2.1
  let δ := min (ε/2) (2 * (ε/2) * l * Fintype.card d)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨F,v,hF,hv,hv',hbd⟩ := ha H hH w hcw
    (fun y hy => hb _ (hT (mem_closedBall_zero_iff.mpr hy.le))) δ hδ
  have he (y) (hy : y ∈ closedBall (0:V) 1) : |w y-v y| ≤ ε := by
    have h := residual_comparison e hl hH hcw hws.1 hws.2 hv
      (fun z hz => (hv' z hz).1) (half_pos hε).le
      (fun z hz => (hv' z hz).2.2.trans (min_le_right _ _)) hbd y hy
    have hδ' : δ ≤ ε/2 := min_le_left _ _
    linarith only [h,hδ',mul_nonneg hε.le (sq_nonneg ‖y‖)]
  let V' := fun z : V => v ((2:ℝ) • z)
  let F' := fun M : Matrix d d ℝ => F ((1/4:ℝ) • M) / (1/4:ℝ)
  have hF' : UnitOperator l' L' F' := by
    simpa only [zero_add,hF.1,sub_zero,F'] using
      Perron.rescale_operator hF 0 (by norm_num : (0:ℝ) < 1/4)
  have hnorm (z : V) : ‖(2:ℝ) • z‖ = 2 * ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨F',V',hF',?_,?_⟩
  · intro y hy
    have hy' : (2:ℝ) • y ∈ ball (0:V) 1 := by
      rw [mem_ball_zero_iff,hnorm]
      linarith only [mem_ball_zero_iff.mp hy]
    have hh : hessian e V' y = (2:ℝ)^2 • hessian e v ((2:ℝ) • y) := by
      simpa only [V',sub_zero] using Perron.hessian_zoom e v y 0 2
    refine ⟨(hv' _ hy').1.comp y (contDiffAt_const.smul contDiffAt_id),?_⟩
    unfold F'
    rw [hh, smul_smul,show (1/4:ℝ)*2^2 = 1 by norm_num,one_smul,(hv' _ hy').2.1,zero_div]
  · intro y hy
    have hy' : (2:ℝ) • y ∈ closedBall (0:V) 1 := by
      rw [mem_closedBall_zero_iff,hnorm]
      linarith only [mem_closedBall_zero_iff.mp hy]
    simpa only [w,T,Function.comp_apply,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,
      one_smul,V'] using he _ hy'

end MAKH.Frozen
