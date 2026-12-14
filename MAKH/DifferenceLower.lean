module

public import MAKH.DifferenceEvaluation
public import MAKH.DifferenceCoefficientsBasic

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p v : V} {R t : ℝ} {α N H M : ℝ≥0} {z : V → Z} {u : V → ℝ}
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- The part of the difference quotient which does not involve D²u.
It is bounded in C^α with a constant independent of t. -/
def low (z : V → Z) (u : V → ℝ) (v : V) (t : ℝ) (x : V) : Data V Z :=
  (t⁻¹ • (z (x+t • v) - z x),
    t⁻¹ • (fderiv ℝ u (x+t • v) - fderiv ℝ u x),0)

section
variable {A B C D' : Type} [MetricSpace A] [NormedAddCommGroup B]
  [NormedAddCommGroup C] [NormedAddCommGroup D']
private theorem holder_last {a : A → B × C × D'} {S : Set A} (h : HolderOnWith N α a S) :
    HolderOnWith N α (fun x => (a x).2.2) S := by
  refine HolderOnWith.of_dist_le ?_
  intro x hx y hy
  have he := h.dist_le hx hy
  simp only [Prod.dist_eq,max_le_iff] at he
  exact he.2.2

private theorem holder_triple {a : A → B} {b : A → C} {S : Set A}
    (ha : HolderOnWith N α a S) (hb : HolderOnWith H α b S) :
    HolderOnWith (max N H) α (fun x => (a x,b x,(0:D'))) S := by
  refine HolderOnWith.of_dist_le ?_
  intro x hx y hy
  simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact max_le ((ha.mono_const (le_max_left N H)).dist_le hx hy)
    ((hb.mono_const (le_max_right N H)).dist_le hx hy)

private theorem norm_triple {a : B} {b : C} {c : ℝ}
    (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖(a,b,(0:D'))‖ ≤ c := by
  simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact max_le ha hb
end

omit [NormedSpace ℝ Z] in
theorem holder_hessian {S : Set V} (h : HolderOnWith N α (state z u) S) :
    HolderOnWith N α (Jet.d2 u) S :=
  holder_last (a:=state z u) h

theorem low_bounds (hz : ContDiffOn ℝ 1 z (ball p (3*R)))
    (hu : ContDiffOn ℝ 2 u (ball p (3*R)))
    (hs : HolderOnWith N α (state z u) (ball p (3*R)))
    (hd : HolderOnWith H α (fderiv ℝ z) (ball p (3*R)))
    (hm : ∀ x ∈ ball p (3*R), ‖fderiv ℝ z x‖ ≤ M ∧ ‖Jet.d2 u x‖ ≤ M)
    (ht : 0 < t) (hr : ‖t • v‖ < R) :
    HolderOnWith (max (H * ‖v‖₊) (N * ‖v‖₊)) α (low z u v t) (ball p (2*R)) ∧
      ∀ x ∈ ball p (2*R), ‖low z u v t x‖ ≤ ↑(M*‖v‖₊) := by
  have hu' : ContDiffOn ℝ 1 (fderiv ℝ u) (ball p (3*R)) :=
    hu.fderiv_of_isOpen isOpen_ball (by norm_num)
  constructor
  · have h₁ := holder_difference hz hd ht hr
    have h₂ := holder_difference hu' (holder_hessian hs) ht hr
    exact holder_triple (D':=V →L[ℝ] V →L[ℝ] ℝ) h₁ h₂
  · intro x hx
    have h₁ := bound_difference hz (fun y hy => (hm y hy).1) ht hr x hx
    have h₂ := bound_difference hu' (fun y hy => (hm y hy).2) ht hr x hx
    exact norm_triple (D':=V →L[ℝ] V →L[ℝ] ℝ) (a:=t⁻¹ • (z (x+t • v)-z x))
      (b:=t⁻¹ • (fderiv ℝ u (x+t • v)-fderiv ℝ u x)) h₁ h₂

variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

/-- Exact linear difference equation from the fundamental theorem of
calculus in the total state. The lower-order terms are the entire RHS. -/
theorem quotient_pair {f : X → Z} {g : X → ℝ} {x w : X}
    (hx : ContDiffAt ℝ 2 g x) (hy : ContDiffAt ℝ 2 g (x+t • w))
    (a : Data X Z →L[ℝ] ℝ)
    (he : a (state f g (x+t • w) - state f g x) = 0) :
    Sharp.pair (coeff a) (Sharp.N (quotient g w t) x) = -a (low f g w t x) := by
  rw [coeff_pair,← add_eq_zero_iff_eq_neg,← map_add]
  have h : (0,0,Jet.d2 (quotient g w t) x) + low f g w t x =
      t⁻¹ • (state f g (x+t • w) - state f g x) := by
    rw [quotient_hessian hx hy]
    simp only [low,state,Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,zero_add,add_zero]
    rfl
  change a ((0,0,Jet.d2 (quotient g w t) x) + low f g w t x) = 0
  rw [h,map_smul,he,smul_zero]

end MAKH.Boot
