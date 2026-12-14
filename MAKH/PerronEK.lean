module

public import MAKH.PerronClassical
public import MAKH.FrozenChainRegular

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

variable [Fintype d] [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]


/-- Uniform one-scale improvement implies both the classical Dirichlet problem
and the normalized interior estimates in the manuscript. -/
theorem pde_of_flatness (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν)
    (hf : Flatness e l L τ ν) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν := by
  obtain ⟨D,hD,hjets⟩ := Frozen.all_jets (V := V) hτ ht hν
  refine ⟨D * 1 / (1/2:ℝ)^2 + D * 1 / ((1/2:ℝ)^(2+ν)), by positivity, ?_, ?_⟩
  · intro G hG w hw
    have hell := fun P N h ↦ (hG.2.2.2 P N h).1
    have hg := hw.mono sphere_subset_closedBall
    obtain ⟨v,hc,hb,hs,htest⟩ := dirichlet e G w hG.2.1 hG.2.2.1 hG.1 hl hell hg
    obtain ⟨a,ha,hbdy⟩ := boundary_bound hg
    have hbnd := Perron.amplitude e hl hell hG.1 hc hs htest
      (fun z hz ↦ by rw [← hb z hz]; exact hbdy z hz)
    refine ⟨v,hc,hb,?_⟩
    intro x hx
    let s := (1-‖x‖)/2
    have hspos : 0 < s := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx))
    have hin : ∀ z ∈ ball x s, ball z s ⊆ ball (0:V) 1 := by
      intro z hz y hy
      rw [mem_ball] at hz hy ⊢
      dsimp [s] at hz hy
      linarith [dist_triangle y z x, dist_triangle y x (0:V), dist_zero_right x]
    have hb' := fun z hz y hy ↦ hbnd y (ball_subset_closedBall (hin z hz hy))
    have hjet := hjets (ball x s) v s a isOpen_ball hspos ha hb'
      (fun z hz ↦ local_approximants e hτ ht hν hf hG (hc.mono ball_subset_closedBall)
        hs htest hspos ha (hin z hz) (hb' z hz))
    have hreg := (hjet.1 x (mem_ball_self hspos)).1
    exact ⟨hreg,equation_at hs htest hx hreg⟩
  · intro G hG v hv hclass
    obtain ⟨hc,hs,htest⟩ := viscosity_of_classical hl hG hclass
    have hp : (0:ℝ) < 1/2 := by norm_num
    have hin : ∀ z ∈ ball (0:V) (1/2), ball z (1/2) ⊆ ball (0:V) 1 := by
      intro z hz y hy
      rw [mem_ball] at hz hy ⊢
      linarith [dist_triangle y z (0:V)]
    have hb' := fun z hz y hy ↦ hv y (ball_subset_closedBall (hin z hz hy))
    have hjet := hjets (ball 0 (1/2)) v (1/2) 1 isOpen_ball hp one_pos hb'
      (fun z hz ↦ local_approximants e hτ ht hν hf hG hc hs htest hp one_pos (hin z hz) (hb' z hz))
    refine ⟨(hjet.1 0 (mem_ball_self hp)).2.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    intro y hy
    have h := hjet.2 y hy 0 (mem_ball_self hp)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by positivity))

end MAKH.Perron
