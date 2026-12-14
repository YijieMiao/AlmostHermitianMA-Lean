module

public import MAKH.PerronIteration

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

variable [Fintype d] {e : d → V}

omit [Fintype d] in
/-- At a C² point the viscosity equation holds classically. -/
theorem equation_at (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    (hx : x ∈ ball (0:V) 1) (hu : ContDiffAt ℝ 2 u x) :
    G (hessian e u x) = 0 := by
  exact le_antisymm (ht x hx u hu (by rw [sub_self]; exact Eventually.of_forall fun _ ↦ le_rfl))
    (hs x hx u hu (by rw [sub_self]; exact Eventually.of_forall fun _ ↦ le_rfl))

/-- Classical solutions pass both viscosity tests for an increasing operator. -/
theorem viscosity_of_classical (hl : 0 < l) (hG : Frozen.UnitOperator l L G)
    (hu : ∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) :
    ContinuousOn u (ball 0 1) ∧ IsSubsolution e G u ∧ IsSupersolution e G u := by
  have hell := fun P N h ↦ (hG.2.2.2 P N h).1
  refine ⟨fun x hx ↦ (hu x hx).1.continuousAt.continuousWithinAt, ?_, ?_⟩
  · intro x hx
    exact fun q hq hm ↦ classical_upper e hl hell (hu x hx).1 (hu x hx).2.ge hq hm
  · intro x hx q hq hm
    have hp := minimum_hessian e (f := u-q) ((hu x hx).1.sub hq) hm
    rw [hessian_sub e (hu x hx).1 hq] at hp
    have h := hell (hessian e q x) _ hp
    rw [add_sub_cancel,(hu x hx).2] at h
    exact sub_nonneg.mp ((mul_nonneg hl.le hp.trace_nonneg).trans h)

variable [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]

/-- The actual viscosity comparison with the rescaled smooth function
in the manuscript, already including both pointwise bounds before any
regularity theorem is used. -/
theorem comparison_exists (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hG : Frozen.UnitOperator l L G) {w : V → ℝ}
    (hc : ContinuousOn w (closedBall 0 1))
    (hw : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 w y)
    {a C μ : ℝ} (ha : ∀ y, ‖y‖ = 1 → |w y| ≤ a)
    (hC : 1 ≤ 2 * Fintype.card d * l * C)
    (hr : ∀ y ∈ ball (0:V) 1, |G (hessian e w y)| ≤ μ) :
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → w y = v y) ∧ IsSubsolution e G v ∧ IsSupersolution e G v ∧
      ∀ y ∈ closedBall (0:V) 1, |v y| ≤ a ∧
        |w y - v y| ≤ C*μ*(1-‖y‖^2) ∧ |w y - v y| ≤ C*μ := by
  have hell := fun P N h ↦ (hG.2.2.2 P N h).1
  obtain ⟨v,hv,hb,hs,ht⟩ := dirichlet e G w hG.2.1 hG.2.2.1 hG.1 hl hell
    (hc.mono sphere_subset_closedBall)
  exact ⟨v,hv,hb,hs,ht,fun y hy ↦
    ⟨Perron.amplitude e hl hell hG.1 hv hs ht (fun z hz ↦ by rw [← hb z hz]; exact ha z hz) y hy,
      compare_residual e hl hell hv hs ht hc hw hb hC hr y hy⟩⟩

end MAKH.Perron
