module

public import MAKH.DifferenceJets

@[expose] public section
noncomputable section
open MAKH.Chart Filter Topology Metric Set TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p v x : E} {t R : ℝ} {u : E → ℝ} {α N : ℝ≥0}

variable [FiniteDimensional ℝ E]

/-- The loss in the finite difference step disappears on passing to
the limit. The Hölder constant of the approximants passes unchanged. -/
theorem pass_holder (p : E) {R : ℝ} (hR : 0 < R) (D M : ℝ≥0)
    (hα : 0 < α) (w : ℕ → E → ℝ) (g : E → ℝ)
    (hs : ∀ i, ContDiffOn ℝ 2 (w i) (ball p (2*R)))
    (hb : ∀ i, ∀ x ∈ ball p (2*R), |w i x| ≤ M)
    (hh : ∀ i, HolderOnWith D α (iteratedFDeriv ℝ 2 (w i)) (closedBall p R))
    (hg : ∀ x ∈ ball p R, Tendsto (fun i => w i x) atTop (𝓝 (g x))) :
    ContDiffOn ℝ 2 g (ball p R) ∧ HolderOnWith D α (Jet.d2 g) (ball p R) := by
  obtain ⟨C,hC,hj⟩ := bounded_jets p hR D α M
  have hsub : closedBall p R ⊆ ball p (2*R) := closedBall_subset_ball (by linarith)
  have hd (i : ℕ) : HolderOnWith D α (Jet.d2 (w i)) (closedBall p R) :=
    (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mpr (hh i)
  have hu : UniformEquicontinuous (fun i (x : closedBall p R) => Jet.d2 (w i) x) := by
    refine uniform_of_modulus (f:=fun i => Jet.d2 (w i))
      hR (power_modulus (α:=(α:ℝ)) hα (D:ℝ)) ?_
    intro i x hx y hy _ _
    have h := (hd i).dist_le hx hy
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h
  obtain ⟨σ,hσ,_,_,hseq⟩ := jet_ascoli (ι:=Unit) (u:=fun i _ => w i)
    (K:=fun _ => closedBall p R) (β:=fun _ => 0) (B:=0)
    (fun _ => isCompact_closedBall _ _) (fun _ => convex_closedBall _ _)
    (fun i _ _ hx => (hs i).contDiffAt (isOpen_ball.mem_nhds (hsub hx)))
    (by simp) hC (fun i _ => hj _ (hs i) (hb i) (hh i)) (fun _ => hu)
  obtain ⟨_,a,b,_,h₁,h₂⟩ := hseq ()
  obtain ⟨hsm,_,heq⟩ := identify_jet_limits (u:=fun i => w (σ i))
    (v:=g) isOpen_ball (fun i => (hs (σ i)).mono (ball_subset_ball (by linarith : R ≤ 2*R)))
    (fun x hx => (hg x hx).comp hσ.tendsto_atTop)
    ((h₁.mono ball_subset_closedBall).tendstoLocallyUniformlyOn)
    ((h₂.mono ball_subset_closedBall).tendstoLocallyUniformlyOn)
  refine ⟨hsm,HolderOnWith.of_dist_le ?_⟩
  intro x hx y hy
  rw [Jet.d2,heq hx, heq hy]
  exact le_of_tendsto ((h₂.tendsto_at (ball_subset_closedBall hx)).dist
    (h₂.tendsto_at (ball_subset_closedBall hy))) (Eventually.of_forall fun i =>
      (hd (σ i)).dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy))

end MAKH.Boot
