module

public import DiniEndpoint.ABComparison
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# First loss at a fixed smooth solution

An alternative to distributional integration by parts uses a single
geodesic in a top direction. Along it f is the normalized first derivative
and q is the exponent in the weight. The first derivatives need only
converge pointwise. No convergence of the second derivatives is assumed.
-/

@[expose] public section
open Filter Set Topology
noncomputable section
namespace MAKH.AB

/-- A restriction to a fixed geodesic. The exponent converges locally at
the initial point, as follows from uniform convergence of first jets. -/
def FirstStep (p : ℕ) (Y : ℕ → ℕ → ℝ) : Prop :=
  ∃ (a d q : ℝ) (f : ℝ → ℝ) (g w : ℕ → ℝ → ℝ), 0 < a ∧
    HasDerivAt f d 0 ∧ (∀ᶠ N in atTop, Y N 0 = weight p d q) ∧
    (∀ x ∈ Icc 0 a, Tendsto (fun N => g N x) atTop (𝓝 (f x))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ N in atTop, ∀ x ∈ Ioo 0 δ, dist (w N x) q < ε) ∧
    ∀ᶠ N in atTop, ContinuousOn (g N) (Icc 0 a) ∧ DifferentiableOn ℝ (g N) (Ioo 0 a) ∧
      ∀ x ∈ Ioo 0 a, weight p (deriv (g N) x) (w N x) ≤ Y N 1

theorem FirstStep.limit {p : ℕ} {Y : ℕ → ℕ → ℝ} (h : FirstStep p Y) :
    Tendsto (fun N => drop (Y N) 0) atTop (𝓝 0) := by
  obtain ⟨a,d,q,f,g,w,ha,hf,hstart,hg,hw,hbound⟩ := h
  have cont : Continuous (fun z : ℝ × ℝ => weight p z.1 z.2) := by
    unfold weight
    fun_prop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hclose⟩ :=
    (Metric.continuousAt_iff.mp (cont.continuousAt (x:=(d,q)))) ε hε
  obtain ⟨δ,hδ,hδ'⟩ := hw η hη
  have hs := hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  obtain ⟨t,⟨ht,hsmall⟩,hnear⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min ha hδ))).and (Metric.tendsto_nhds.mp hs (η/2) (by positivity))).exists
  obtain ⟨hta,htδ⟩ := lt_min_iff.mp hsmall
  have hlim : Tendsto (fun N => _root_.slope (g N) 0 t) atTop (𝓝 (_root_.slope f 0 t)) := by
    simp only [slope_def_field]
    exact ((hg t ⟨ht.le,hta.le⟩).sub (hg 0 ⟨le_rfl,ha.le⟩)).div_const _
  filter_upwards [hstart,hδ',hbound,Metric.tendsto_nhds.mp hlim (η/2) (by positivity)]
    with N hN hwN hb hdiff
  obtain ⟨x,hx,heq⟩ := exists_deriv_eq_slope' (g N) ht
    (hb.1.mono (Icc_subset_Icc_right hta.le)) (hb.2.1.mono (Ioo_subset_Ioo_right hta.le))
  have h1 : dist (deriv (g N) x) d < η := by
    rw [heq]
    exact (dist_triangle _ (_root_.slope f 0 t) _).trans_lt
      (by linarith only [hdiff,hnear])
  have h2 := hwN x ⟨hx.1,hx.2.trans htδ⟩
  have h3 : dist (deriv (g N) x,w N x) (d,q) < η := by
    rw [Prod.dist_eq]
    exact max_lt h1 h2
  have h4 : |weight p (deriv (g N) x) (w N x) - weight p d q| < ε := by
    simpa only [Real.dist_eq] using hclose h3
  have h5 := hb.2.2 x ⟨hx.1,hx.2.trans hta⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (drop_nonneg _ _),drop,hN]
  exact max_lt (by simpa using (show weight p d q - Y N 1 < ε from
    by linarith only [(abs_lt.mp h4).1,h5])) hε

end MAKH.AB
