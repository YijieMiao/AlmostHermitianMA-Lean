module

public import MAKH.TorusNorms
public import MAKH.Levi

@[expose] public section

/-! Normalization of the real metric and its Levi-Civita connection.
The norm on the covering model is used for topology only. The geometric
norm is the norm for ω(X,JY), which in these coordinates is twice the
ordinary real dot product before taking square roots. -/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.Flat
variable {n : ℕ}

def dot (n : ℕ) : Cover n →L[ℝ] Cover n →L[ℝ] ℝ :=
  ∑ i : Fin n,
    let X := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (component i)
    let Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (component i)
    (2:ℝ) • (X.smulRight X + Y.smulRight Y)

theorem dot_eval (u v : Cover n) :
    dot n u v = ∑ i, 2 * ((u i).1 * (v i).1 + (u i).2 * (v i).2) := by
  simp [dot,mul_add,component]

theorem metric_pair (u v : Cover n) : dot n u v = background u (complexJ n v) := by
  simp [dot_eval,background,torusPair,complexJ_apply]

theorem dot_metric (n : ℕ) :
    Chart.IsChartMetric univ (fun _ => dot n) := by
  refine ⟨isOpen_univ,contDiffOn_const,fun _ _ u v => ?_,fun _ _ u hu => ?_⟩
  · rw [dot_eval,dot_eval]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [metric_pair]
    exact torusPair_pos (fun _ => zero_lt_one) hu

theorem flat_christoffel (x : Cover n) :
    Chart.christoffel (fun _ => dot n) x = 0 := by
  exact ((dot_metric n).unique (mem_univ x) (Γ := 0) (by simp) (by simp)).symm

theorem covariant_hessian (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    Chart.realHessian (Chart.christoffel (fun _ => dot n) 0) (inChart u p) 0 X Y =
      Hess (inChart u p) 0 X Y := by
  simp [Chart.realHessian,flat_christoffel,Hess]

theorem complex_parallel (x X Y : Cover n) :
    Chart.covJ (Chart.christoffel (fun _ => dot n) x) (fun _ => complexJ n) x X Y = 0 := by
  simp [Chart.covJ,flat_christoffel]

theorem transition_deriv (p q : Torus n) {x : Cover n}
    (h : p + project x ∈ ball q (1/4)) :
    HasFDerivAt (fun y : Cover n => sectionVec (p + project y - q))
      (ContinuousLinearMap.id ℝ _) x := by
  exact (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x).const_add
    (sectionVec (p + project x - q))).congr_of_eventuallyEq (transition_translation p q h)

theorem dot_axis (X : Cover n) (k : Fin n × Bool) :
    dot n (axis k) X = 2 * (if k.2 then (X k.1).2 else (X k.1).1) := by
  rw [dot_eval,Finset.sum_eq_single k.1]
  · rcases k with ⟨i,b⟩
    cases b <;> simp_all [axis,eX,eY,axisX,axisY]
  · intro j _ hj
    rcases k with ⟨i,b⟩
    cases b <;> simp_all [axis,eX,eY]
  · simp

def unitAxis (k : Fin n × Bool) : Cover n := (√2)⁻¹ • axis k

theorem orthonormal_axis (k l : Fin n × Bool) :
    dot n (unitAxis k) (unitAxis l) = if k = l then 1 else 0 := by
  have hs : (√2)⁻¹ * ((√2)⁻¹ * 2) = 1 := by
    field_simp
    norm_num
  simp only [unitAxis,map_smul,_root_.smul_apply,smul_eq_mul,dot_axis]
  rcases k with ⟨i,b⟩
  rcases l with ⟨j,c⟩
  cases b <;> cases c <;> by_cases h : i = j <;>
    simp [h,axis,eX,eY,axisX,axisY,hs]

theorem unitAxis_total (X Y : Cover n)
    (h : ∀ k : Fin n × Bool, dot n (unitAxis k) X = dot n (unitAxis k) Y) : X = Y := by
  have he (k : Fin n × Bool) := mul_left_cancel₀ (by positivity : (√2:ℝ)⁻¹ ≠ 0)
    (show (√2)⁻¹ * dot n (axis k) X = (√2)⁻¹ * dot n (axis k) Y by
      simpa only [unitAxis,map_smul,_root_.smul_apply,smul_eq_mul] using h k)
  funext i
  ext
  · simpa [dot_axis] using he (i,false)
  · simpa [dot_axis] using he (i,true)

theorem grad_orthonormal (u : Torus n → ℝ) (p : Torus n) :
    gradSize u p = √(∑ k, (fderiv ℝ (inChart u p) 0 (unitAxis k)) ^ 2) := by
  rw [gradSize,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [unitAxis,map_smul,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem hess_orthonormal (u : Torus n → ℝ) (p : Torus n) :
    hessSize (Hess (inChart u p) 0) =
      √(∑ k, ∑ l, (Chart.realHessian (Chart.christoffel (fun _ => dot n) 0)
        (inChart u p) 0 (unitAxis k) (unitAxis l)) ^ 2) := by
  simp only [covariant_hessian,unitAxis,map_smul,_root_.smul_apply,
    smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp_rw [←Finset.mul_sum]
  rw [hessSize,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2⁻¹),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2⁻¹),←mul_assoc,←sq,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  ring

end MAKH.Flat
