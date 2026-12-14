module

public import MAKH.DifferenceDomain
public import MAKH.DifferenceLimit

@[expose] public section
noncomputable section
open MAKH.Chart Filter Topology Metric Set TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "X" => EuclideanSpace ℝ (Fin (n+1))
set_option maxHeartbeats 1200000

/-- Directional regularity by finite differences. The equation is
required only on one interior ball and only for small positive increments.
The a priori seminorms of the quotients need not be bounded as t → 0. -/
theorem derivative_holder (u : X → ℝ) (v p : X) {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {N : ℝ≥0}
    (hu : ContDiffOn ℝ 2 u (ball p (3*R))) (h2 : HolderOnWith N α (Jet.d2 u) (ball p (3*R)))
    {l L : ℝ} {Ka K : ℝ≥0}
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ a : X → Matrix d d ℝ,
      UniformlyEllipticOn (ball p (2*R)) a l L ∧
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball p (2*R))) ∧
      HolderOnWith K α (fun x => Sharp.pair (a x) (Sharp.N (quotient u v t) x))
        (ball p (2*R))) :
    ∃ B : ℝ≥0, ContDiffOn ℝ 2 (fun x => fderiv ℝ u x v) (ball p R) ∧
      HolderOnWith B α (Jet.d2 (fun x => fderiv ℝ u x v)) (ball p R) := by
  obtain ⟨M,hb⟩ := quotient_bound v hR hu
  obtain ⟨C,_,hsch⟩ := exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
    (n:=n) hα hα' l L ⟨(Ka:ℝ) * R ^ (α:ℝ),by positivity⟩
  let B := (C * (R ^ (-(2 + (α:ℝ))) * (M:ℝ) + K)).toNNReal
  have hsub : ball p (2*R) ⊆ ball p (3*R) := ball_subset_ball (by linarith)
  have ht : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => ‖t • v‖) := (continuous_id.smul continuous_const).norm
    simpa using (h.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiffOn ℝ 2 (quotient u v t) (ball p (2*R)) ∧
      (∀ x ∈ ball p (2*R), |quotient u v t x| ≤ M) ∧
      HolderOnWith B α (iteratedFDeriv ℝ 2 (quotient u v t)) (closedBall p R) := by
    filter_upwards [he,hb,ht.eventually (gt_mem_nhds hR)] with t he' hb' ht'
    obtain ⟨a,ha,hc,hf⟩ := he'
    have hd (x) (hx : x ∈ ball p (2*R)) := shift_ball hx (show ‖t • v‖ < R from ht')
    have hs : ContDiffOn ℝ 2 (quotient u v t) (ball p (2*R)) := by
      refine isOpen_ball.contDiffOn_iff.mpr fun x hx => quotient_contDiff
        (isOpen_ball.contDiffOn_iff.mp hu (hsub hx))
        (isOpen_ball.contDiffOn_iff.mp hu (hd x hx))
    obtain ⟨H,hH⟩ := holder_quotient isOpen_ball hu h2 hsub hd
    refine ⟨hs,hb',hsch (Ka:=Ka) (K:=K) hR ha hc le_rfl hs hb' ?_ ?_⟩
    · intro ρ hρ
      exact ⟨H,(TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mp
        (hH.mono (closedBall_subset_ball hρ))⟩
    · exact hf
  obtain ⟨t,ht⟩ := Filter.exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually hi)
  let s := fun i : ℕ => t (i+k)
  have hs : Tendsto s atTop (𝓝[>] 0) := ht.comp (tendsto_add_atTop_nat k)
  have h (i : ℕ) := hk (i+k) (Nat.le_add_left k i)
  refine ⟨B,pass_holder p hR B M hα (fun i => quotient u v (s i)) _
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2) ?_⟩
  intro x hx
  have hx' := (ball_subset_ball (by linarith : R ≤ 3*R)) hx
  exact (quotient_limit ((isOpen_ball.contDiffOn_iff.mp hu hx').differentiableAt (by simp)) v).comp hs

end MAKH.Boot
