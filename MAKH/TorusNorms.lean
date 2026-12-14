module

public import MAKH.TorusForms

@[expose] public section

/-! Metric norms using the global parallel frame of the flat torus.
Each inverse-metric contraction contributes a factor of 1/2 before taking
the square root. The sup norm is bounded separately for every smooth input. -/

noncomputable section
open Set Filter Topology Metric
open scoped Manifold ContDiff
namespace MAKH.Flat

variable {n : ℕ}

def axis (k : Fin n × Bool) : Cover n := if k.2 then eY k.1 else eX k.1

def gradSize (u : Torus n → ℝ) (p : Torus n) :=
  √((∑ k : Fin n × Bool, (fderiv ℝ (inChart u p) 0 (axis k))^2) / 2)

def hessSize (H : Cover n →L[ℝ] Cover n →L[ℝ] ℝ) :=
  √(∑ k : Fin n × Bool, ∑ l : Fin n × Bool, (H (axis k) (axis l))^2) / 2

def hessSup (u : Torus n → ℝ) :=
  sSup (range (fun p => hessSize (Hess (inChart u p) 0)))

theorem axis_bound (i : Fin n) (k : Fin n × Bool) :
    ‖component i (axis k)‖ ≤ 1 := by
  change ‖axis k i‖ ≤ 1
  rcases k with ⟨j,b⟩
  cases b <;> by_cases h : i = j <;> simp [axis,eX,eY,axisX,axisY,Prod.norm_def,h]

theorem gradSize_bound {u : Two → ℝ} (hu : ContDiff ℝ ∞ (lift2 u)) (i : Fin n)
    {C : ℝ} (h : ∀ z, ‖fderiv ℝ (lift2 u) z‖ ≤ C) (p : Torus n) :
    gradSize (singleLift i u) p ≤ √((n : ℝ) * C^2) := by
  let z := rep2 (p i)
  rw [gradSize, single_chart i u p (wrap_rep2 _), affine_d (hu.differentiable (by simp)),
    map_zero, add_zero]
  apply Real.sqrt_le_sqrt
  have ha (k : Fin n × Bool) :
      ((fderiv ℝ (lift2 u) z).comp (component i) (axis k))^2 ≤ C^2 := by
    apply sq_le_sq.mpr
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (lift2 u) z).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (axis_bound i k)).trans
        ((h z).trans (le_abs_self C)))
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => ha k)) (by norm_num : (0:ℝ) ≤ 2))
  simp
  nlinarith

theorem hessSize_lower (H : Cover n →L[ℝ] Cover n →L[ℝ] ℝ) (k : Fin n × Bool) :
    H (axis k) (axis k) / 2 ≤ hessSize H := by
  refine div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (by norm_num)
  exact (Finset.single_le_sum (f := fun l => (H (axis k) (axis l)) ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun j => ∑ l, (H (axis j) (axis l)) ^ 2)
      (fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ k))

theorem hess_under_cover {u : Torus n → ℝ}
    (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ u) (x : Cover n) :
    Hess (inChart u (project x)) 0 = Hess (u ∘ project) x := by
  rw [inChart_project]
  ext X Y
  have h := affine_Hess (((smooth_cover _).mp hu).of_le (by simp))
    (ContinuousLinearMap.id ℝ (Cover n)) x 0 X Y
  rw [map_zero,add_zero] at h
  exact h

theorem hess_bdd {u : Torus n → ℝ}
    (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ u) :
    BddAbove (range (fun p => hessSize (Hess (inChart u p) 0))) := by
  have hd : ContDiff ℝ ∞ (Hess (u ∘ project)) :=
    (((smooth_cover _).mp hu).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hc : Continuous (fun x => hessSize (Hess (u ∘ project) x)) := by
    have := hd.continuous
    unfold hessSize
    fun_prop
  apply ((isCompact_closedBall (0 : Cover n) 1).bddAbove_image hc.continuousOn).mono
  rintro _ ⟨p,rfl⟩
  refine ⟨sectionVec p,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (norm_rep2_le _).trans (by norm_num)
  · dsimp only
    rw [← hess_under_cover hu,project_section]

theorem single_center {u : Two → ℝ} (hu : ContDiff ℝ ∞ (lift2 u)) (i : Fin n) :
    deriv (deriv (fun t => lift2 u (t,0))) 0 =
    Hess (inChart (singleLift i u) 0) 0 (eX i) (eX i) := by
  have hv := ((smooth_iff_lift _).mpr ((smooth_cover _).mp (single_smooth hu i)) 0)
  have hh := Chart.deriv_deriv_line (hv.of_le (by simp)) (eX i)
  have he : (fun t : ℝ => inChart (singleLift i u) 0 (0 + t • eX i)) =
      (fun t => lift2 u (t,0)) := by
    funext t
    simp [inChart,singleLift,eX,axisX,project,lift2,wrap]
  rw [he] at hh
  exact hh

theorem hess_tendsto {u : ℕ → Two → ℝ} (hu : ∀ N, ContDiff ℝ ∞ (lift2 (u N)))
    (hd : Tendsto (fun N => deriv (deriv (fun t => lift2 (u N) (t,0))) 0) atTop atTop)
    (i : Fin n) : Tendsto (fun N => hessSup (singleLift i (u N))) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [(Filter.tendsto_atTop.1 hd) (2*b)] with N h
  rw [single_center (hu N) i] at h
  apply le_trans (b := hessSize (Hess (inChart (singleLift i (u N)) 0) 0))
  · exact le_trans (by linarith : b ≤ Hess (inChart (singleLift i (u N)) 0) 0 (eX i) (eX i) / 2)
      (hessSize_lower _ (i,false))
  · exact le_csSup (hess_bdd (single_smooth (hu N) i)) (mem_range_self (0 : Torus n))

end MAKH.Flat
