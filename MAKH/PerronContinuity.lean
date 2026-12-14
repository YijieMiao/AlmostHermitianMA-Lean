module

public import MAKH.PerronBoundary

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

variable [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {e : OrthonormalBasis d ℝ V} {g : V → ℝ}

variable (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hz : G 0 = 0) (hg : ContinuousOn g (sphere 0 1))
    (hconc : ConcaveOn ℝ univ G)

include hl hell hz hg hconc

/-- For every error ε a single homothety ratio t works for every
translation of the contracted ball that stays inside the unit ball. -/
theorem envelope_contract (e : OrthonormalBasis d ℝ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ a : V, ‖a‖ ≤ 1-t →
      ∀ x ∈ closedBall (0:V) 1, envelope e G g (a + t • x) ≤ envelope e G g x + ε := by
  obtain ⟨C,hC,hb⟩ := boundary_control hl hell hz hg e (half_pos hε)
  obtain ⟨σ,hσ,hs⟩ := exists_between (show 0 < min 1 (ε/(4*C)) by positivity)
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  let t := 1-σ
  have ht : 0 < t := sub_pos.mpr hs₁
  have ht' : t < 1 := sub_lt_self _ hσ
  have hCσ : σ*(4*C) < ε := (lt_div_iff₀ (by positivity : 0 < 4*C)).mp hs₂
  refine ⟨t,ht,ht',?_⟩
  intro a ha x hx
  let T (z : V) := a + t • z
  have hT (z) : ‖T z‖ ≤ (1-t) + t * ‖z‖ := by
    apply (norm_add_le a (t • z)).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact add_le_add ha le_rfl
  have hclosed : MapsTo T (closedBall 0 1) (closedBall 0 1) := by
    intro z hz'
    have h : ‖z‖ ≤ 1 := by simpa using hz'
    rw [mem_closedBall,dist_zero_right]
    linarith only [hT z,mul_le_mul_of_nonneg_left h ht.le]
  have hopen : MapsTo T (ball 0 1) (ball 0 1) := by
    intro z hz'
    have h : ‖z‖ < 1 := by simpa using hz'
    rw [mem_ball,dist_zero_right]
    linarith only [hT z,mul_lt_mul_of_pos_left h ht]
  have hbdy (p) (hp : ‖p‖ = 1) : envelope e G g (T p) ≤ g p + ε := by
    have hh := hb p hp (T p) (hclosed (by simpa using hp.le))
    have hdiff : ‖T p-p‖ ≤ (1-t)+(1-t) := by
      have he : T p-p = a - (1-t) • p := by rw [sub_smul,one_smul]; unfold T; abel
      rw [he]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht'), hp, mul_one]
      exact add_le_add ha le_rfl
    have hs' := mul_le_mul_of_nonneg_left hdiff hC.le
    rw [show 1-t = σ by unfold t; ring] at hs'
    linarith only [(le_abs_self _).trans hh, hs', hCσ]
  apply envelope_le hl hell hz hg
  intro f hf
  have hcT : Continuous T := by unfold T; fun_prop
  have hf' : Candidate e G g (fun y ↦ f (T y) - ε) := by
    refine ⟨(hf.1.comp hcT.continuousOn hclosed).sub continuousOn_const, ?_,
      hf.2.2.contract hconc hz ht ht'.le hopen ε⟩
    intro p hp
    have hfp := le_envelope hl hell hz hg hf (hclosed (show p ∈ closedBall (0:V) 1 by
      simpa using hp.le))
    exact sub_le_iff_le_add.mpr (hfp.trans (hbdy p hp))
  exact sub_le_iff_le_add.mp (le_envelope hl hell hz hg hf' hx)

/-- The Perron envelope is continuous up to the sphere. In the interior
apply the comparison with a contraction in both directions. At a boundary
point use the two affine barriers directly. -/
theorem envelope_continuous (e : OrthonormalBasis d ℝ V) :
    ContinuousOn (envelope e G g) (closedBall 0 1) := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  rcases hx'.lt_or_eq with hi | hi
  · obtain ⟨t,_,ht,h⟩ := envelope_contract hl hell hz hg hconc e (half_pos hε)
    have hxt : ‖x - t • x‖ < 1-t := by
      rw [show x - t • x = (1-t) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)]
      exact mul_lt_of_lt_one_right (sub_pos.mpr ht) hi
    have h₁ : ∀ᶠ y in 𝓝 x, ‖y - t • x‖ < 1-t :=
      (show ContinuousAt (fun y ↦ ‖y - t • x‖) x by fun_prop).eventually_lt
        continuousAt_const hxt
    have h₂ : ∀ᶠ y in 𝓝 x, ‖x - t • y‖ < 1-t :=
      (show ContinuousAt (fun y ↦ ‖x - t • y‖) x by fun_prop).eventually_lt
        continuousAt_const hxt
    filter_upwards [self_mem_nhdsWithin, h₁.filter_mono nhdsWithin_le_nhds,
      h₂.filter_mono nhdsWithin_le_nhds] with y hy hy₁ hy₂
    have hxy := h _ hy₁.le x hx
    have hyx := h _ hy₂.le y hy
    rw [sub_add_cancel] at hxy hyx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hxy,hyx,hε]
  · obtain ⟨C,_,h⟩ := boundary_control hl hell hz hg e (half_pos hε)
    have he : ∀ᶠ y in 𝓝 x, ε/2 + C * ‖y-x‖ < ε := by
      have hc : ContinuousAt (fun y ↦ ε/2 + C * ‖y-x‖) x := by fun_prop
      exact hc.eventually_lt continuousAt_const (by simpa using half_lt_self hε)
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with y hy hy'
    rw [Real.dist_eq, ← envelope_boundary hl hell hz hg e x hi]
    exact (h x hi y hy).trans_lt hy'

end MAKH.Perron
