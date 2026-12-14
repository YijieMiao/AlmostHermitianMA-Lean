module

public import MAKH.BTLineEquivalence
public import MAKH.BTBlocki

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  {u φ F : M → ℝ} {b : ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)] in
/-- The local bounds are for the compensated potentials. They imply
a genuine global bound on the original potential, with no need for
continuity of that potential. -/
theorem globally_bounded_of_local_potential
    (h : ∀ p : M, ∃ r : ℝ, 0 < r ∧ ∃ ψ : E → ℝ, ContinuousAt ψ (chartAt E p p) ∧
      ∃ B : ℝ, ∀ y ∈ ball (chartAt E p p) r, |(localPotential E u p + ψ) y| ≤ B) :
    ∃ C : ℝ, ∀ y, |u y| ≤ C := by
  have hloc (p : M) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ q in 𝓝 p, |u q| ≤ A := by
    obtain ⟨r,hr,ψ,hψ,B,hB⟩ := h p
    have hp := (chartAt E p).continuousAt (mem_chart_source E p)
    refine ⟨|B| + |ψ (chartAt E p p)| + 1,by positivity,?_⟩
    filter_upwards [hp.eventually (ball_mem_nhds _ hr),
      (chartAt E p).open_source.mem_nhds (mem_chart_source E p),
      (hψ.comp hp).eventually (ball_mem_nhds _ zero_lt_one)] with q hq hq' hh
    have hc := hB _ hq
    rw [Pi.add_apply,localPotential,Function.comp_apply,(chartAt E p).left_inv hq'] at hc
    simp only [Function.comp_apply,Real.dist_eq] at hh
    obtain ⟨h₁,h₂⟩ := abs_le.mp hc
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hh
    apply abs_le.mpr
    have h₅ := le_abs_self B
    have h₆ := le_abs_self (ψ (chartAt E p p))
    have h₇ := neg_le_abs (ψ (chartAt E p p))
    constructor <;> linarith
  choose A hA hU using hloc
  let U := fun p => {y | |u y| ≤ A p}
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover U (fun p _ => hU p)
  refine ⟨∑ p ∈ s, A p,fun y => ?_⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hp',hy⟩ := mem_iUnion.mp hp
  exact (show |u y| ≤ A p from hy).trans
    (Finset.single_le_sum (fun p _ => hA p) hp')

theorem BoundedLineBT.bounded (h : BoundedLineBT n J ωg u F) :
    ∃ C : ℝ, ∀ y, |u y| ≤ C := by
  apply globally_bounded_of_local_potential (E:=E)
  intro p
  obtain ⟨r,hr,_,_,_,ψ,hψ,_,hb,_⟩ := h.2 p _ (mem_extChartAt_target (I:=I₀) p)
  exact ⟨r,hr,ψ,(hψ _ (mem_closedBall_self hr.le)).1.continuousAt,hb⟩

theorem CommonBT.bounded (h : CommonBT n J ωg u φ) :
    ∀ f ∈ ({u,φ} : Set (M → ℝ)), ∃ C : ℝ, ∀ y, |f y| ≤ C := by
  intro f hf
  apply globally_bounded_of_local_potential (E:=E)
  intro p
  obtain ⟨r,hr,_,_,_,ψ,hψ,hb,_⟩ := h.2.2 p _ (mem_extChartAt_target (I:=I₀) p)
  exact ⟨r,hr,ψ,(hψ _ (mem_closedBall_self hr.le)).1.continuousAt,(hb f hf).2⟩

end MAKH.PaperOne
