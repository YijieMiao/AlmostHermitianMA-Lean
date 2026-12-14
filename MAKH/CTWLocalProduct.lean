module

public import MAKH.CTWLocalIBP

@[expose] public section

noncomputable section
open Metric Filter Set Topology TopologicalSpace MeasureTheory TauCeti TauCeti.PDE InnerProductSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace MAKH.CTW

variable {d : Type*} [Fintype d]
local notation "F₀" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {V : Opens (EuclideanSpace ℝ d)}

variable {a : (EuclideanSpace ℝ d) → Matrix d d ℝ} {u : (EuclideanSpace ℝ d) → ℝ}

/-- Classical product rule in coordinates on an open set; no extension
of the coefficients as differentiable functions is required. -/
theorem local_divergence_eq (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) V)
    (hu : ContDiffOn ℝ 2 u V) (x : F₀) (hx : x ∈ V) :
    localDivergence a u x = (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) +
      ∑ i, ∑ j, fderiv ℝ (fun z => a z i j) x (e i) * fderiv ℝ u x (e j) := by
  have hd : ContDiffOn ℝ 1 (fderiv ℝ u) V := hu.fderiv_of_isOpen V.isOpen (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hd.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds hx)
  have hda (i j : d) : DifferentiableAt ℝ (fun z => a z i j) x :=
    ((ha i j).differentiableOn (by simp)).differentiableAt (V.isOpen.mem_nhds hx)
  have hdj (j : d) : DifferentiableAt ℝ (fun z => fderiv ℝ u z (e j)) x :=
    hdd.clm_apply (differentiableAt_const _)
  unfold localDivergence localFlux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_fun_sum (A := fun j z => a z i j * fderiv ℝ u z (e j))
    (fun j _ => (hda i j).mul (hdj j)),_root_.sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (hda i j) (hdj j),fderiv_clm_apply hdd (differentiableAt_const (e j))]
  simp [mul_comm]

/-- The first-order correction for the drift after passing to divergence form. -/
theorem corrected_trace (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) V)
    (hu : ContDiffOn ℝ 2 u V) (b : F₀ → F₀) (x : F₀) (hx : x ∈ V) (t g : ℝ)
    (h : 2*g = (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) +
      fderiv ℝ u x (b x)) :
    driftForm (divergenceDrift a b x) t (∇ u x) =
      t * localDivergence a u x + t * (-2 * g) := by
  rw [driftForm_apply, real_inner_comm, inner_gradient_left,divergenceDrift,map_sub,map_sum]
  simp only [map_smul,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm,local_divergence_eq ha hu x hx]
  linear_combination t * h

end MAKH.CTW
