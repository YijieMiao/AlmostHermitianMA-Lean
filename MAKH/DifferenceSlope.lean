module

public import MAKH.DifferenceSecant

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a condition holds in a neighbourhood of the derivative at q,
it holds for the full slope on every sufficiently short chord near q.
The control of the slope is simultaneous in the two endpoints. -/
theorem slopeMean_local {F : E → ℝ} {q : E} (hf : ContDiffAt ℝ ∞ F q)
    {W : Set (E →L[ℝ] ℝ)} (hw : W ∈ 𝓝 (fderiv ℝ F q)) :
    ∃ S ∈ 𝓝 q, ∃ K M : ℝ≥0,
      (∀ x ∈ S, ∀ y ∈ S, slopeMean F x y ∈ W ∧ ‖slopeMean F x y‖ ≤ M ∧
        slopeMean F x y (y-x) = F y - F x) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S,
        dist (slopeMean F x y) (slopeMean F x' y') ≤ K * max (dist x x') (dist y y') := by
  have hd := hf.fderiv_right (m:=1) (by simp)
  obtain ⟨K,V,hV,hk⟩ := hd.exists_lipschitzOnWith
  have hc : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ 1 F z :=
    (hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hc)
  obtain ⟨r,hr,hw'⟩ := Metric.mem_nhds_iff.mp hw
  let ε := min δ (r / (K+1 : ℝ))
  let S := ball q ε
  have he : 0 < ε := lt_min hδ (by positivity)
  have he' : S ⊆ V ∩ {z | ContDiffAt ℝ 1 F z} :=
    (ball_subset_ball (min_le_left _ _)).trans hsub
  have hL := hk.mono (he'.trans inter_subset_left)
  have hp : q ∈ S := mem_ball_self he
  have hM : 0 ≤ r + ‖fderiv ℝ F q‖ := by positivity
  refine ⟨S,ball_mem_nhds q he,K,⟨_,hM⟩,?_,
    fun _ hx _ hy _ hx' _ hy' => slopeMean_dist (convex_ball q ε) hL hx hy hx' hy'⟩
  intro x hx y hy
  have hb : dist (slopeMean F x y) (fderiv ℝ F q) < r := by
    have h := slopeMean_dist (convex_ball q ε) hL hx hy hp hp
    rw [slopeMean_self] at h
    have hm := max_lt (mem_ball.mp hx) (mem_ball.mp hy)
    have he'' := (lt_div_iff₀ (by positivity : (0:ℝ) < K+1)).mp
      (hm.trans_le (min_le_right _ _))
    have hm0 : 0 ≤ max (dist x q) (dist y q) := dist_nonneg.trans (le_max_left _ _)
    exact h.trans_lt (by nlinarith only [he'',hm0])
  refine ⟨hw' (mem_ball.mpr hb),?_,slopeMean_apply (convex_ball q ε)
    (fun _ hz => (show ContDiffAt ℝ 1 F _ from (he' hz).2).differentiableAt_one)
    hL.continuousOn hx hy⟩
  rw [dist_eq_norm] at hb
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hb.le le_rfl)

end MAKH.Boot
