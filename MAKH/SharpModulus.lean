module

public import MAKH.SharpCompact
public import MAKH.SharpError
public import MAKH.JetTaylor
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
open Matrix Set Metric Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
noncomputable section
namespace MAKH.Sharp
open MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq d] [DecidableEq ι]

def coordCost (d : Type*) [Fintype d] [DecidableEq d] : ℝ :=
  ∑ i : d, ∑ j : d, ‖Matrix.single i j (1:ℝ)‖

theorem coordCost_nonneg (d : Type*) [Fintype d] [DecidableEq d] : 0 ≤ coordCost d := by
  unfold coordCost
  positivity

theorem entry_norm {A : Matrix d d ℝ} {b : ℝ} (h : ∀ i j, |A i j| ≤ b) :
    ‖A‖ ≤ coordCost d * b := by
  have he : (∑ i, ∑ j, A i j • Matrix.single i j (1:ℝ)) = A := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv => lhs; rw [← he]
  simp only [coordCost, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

theorem d2_entry (B : Space d →L[ℝ] Space d →L[ℝ] ℝ) (i j : d) :
    |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖B‖ := by
  rw [← Real.norm_eq_abs]
  exact ((B (EuclideanSpace.single i 1)).unit_le_opNorm _ (by simp)).trans
    (B.unit_le_opNorm _ (by simp))

theorem N_le (u : Space d → ℝ) (x : Space d) :
    ‖N u x‖ ≤ coordCost d * ‖Jet.d2 u x‖ := entry_norm (d2_entry (Jet.d2 u x))

theorem N_diff (u : Space d → ℝ) (x y : Space d) :
    ‖N u x - N u y‖ ≤ coordCost d * ‖Jet.d2 u x - Jet.d2 u y‖ :=
  entry_norm (d2_entry (Jet.d2 u x - Jet.d2 u y))

omit [DecidableEq d] in
theorem d2_norm (u : Space d → ℝ) (x : Space d) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖Jet.d2 u x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n:=1), norm_iteratedFDeriv_one]; rfl

omit [DecidableEq d] in
theorem qualitative {u : Space d → ℝ} {p : Space d} {R : ℝ} {α M : ℝ≥0}
    (ha : α ≤ 1) (hu : ∀ x ∈ closedBall p R, ContDiffAt ℝ 3 u x)
    (hm : ∀ x ∈ closedBall p R, ‖Jet.d2 u x‖ ≤ M) :
    ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ 2 u) (closedBall p R) := by
  have hc : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 u) (closedBall p R) :=
    fun x hx => ((hu x hx).iteratedFDeriv_right (by norm_num)).contDiffWithinAt
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_closedBall p R)
    (isCompact_closedBall _ _)
  exact ⟨_, hK.holderOnWith_of_norm_le (fun x hx => (d2_norm u x).le.trans (hm x hx)) ha⟩

/-- The radius is selected using just the common C² modulus, not a power of
the distance. In particular it does not depend on a C³ norm. -/
theorem radius (d : Type*) [Fintype d] [DecidableEq d]
    {α : ℝ≥0} (hα : 0 < α) 
    {C H δ : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ H) (hd : 0 < δ) :
    ∃ t r : ℝ, 0 < t ∧ 0 < r ∧ ∀ s : ℝ, 0 ≤ s → s ≤ r →
      C * s ^ (α:ℝ) < δ ∧
      ∀ a : ℝ, a < t →
        C * s ^ (α:ℝ) + (C * coordCost d * a + C * s ^ (α:ℝ) * H) < δ := by
  let b := C * coordCost d
  have hb : 0 ≤ b := mul_nonneg hc (coordCost_nonneg d)
  let t := (δ/2) / (b+1)
  have ht : 0 < t := by unfold t; positivity
  have hbt : b * t < δ/2 := by
    calc b * t < (b+1)*t := by nlinarith
      _ = δ/2 := mul_div_cancel₀ _ (by positivity)
  let f := fun s : ℝ => C * s ^ (α:ℝ) + (b * t + C * s ^ (α:ℝ) * H)
  have hf : Continuous f := by
    have ha' : 0 < (α:ℝ) := hα
    unfold f
    fun_prop
  have hf0 : f 0 < δ := by
    have ha' : 0 < (α:ℝ) := hα
    simp [f, Real.zero_rpow ha'.ne']
    linarith
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.eventually (gt_mem_nhds hf0))
  refine ⟨t,r/2,ht,half_pos hr,?_⟩
  intro s hs hsr
  have hfs : f s < δ := hr' (show s ∈ ball 0 r by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs]; linarith)
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hfs, ?_⟩
  intro a ha
  exact lt_of_le_of_lt (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left ha.le hb) le_rfl)) hfs

theorem matrix_diff {u : Space d → ℝ} {x y : Space d} {P Q : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ}
    {A B : Matrix ι ι ℂ} {C H D : ℝ}
    (hp : ‖P‖ ≤ C) (hn : ‖N u y‖ ≤ H) (he : ‖A-B‖ ≤ D) (hd : ‖P-Q‖ ≤ D) :
    ‖A + P (N u x) - (B + Q (N u y))‖ ≤
      D + (C * coordCost d * ‖Jet.d2 u x - Jet.d2 u y‖ + D * H) := by
  rw [add_sub_add_comm, show P (N u x) - Q (N u y) =
      P (N u x - N u y) + (P-Q) (N u y) by
        rw [map_sub, _root_.sub_apply]; abel]
  refine (norm_add_le _ _).trans (add_le_add he ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [mul_assoc]
    exact (P.le_opNorm _).trans (mul_le_mul hp (N_diff u x y)
      (norm_nonneg _) ((norm_nonneg P).trans hp))
  exact ((P-Q).le_opNorm _).trans (mul_le_mul hd hn (norm_nonneg _) ((norm_nonneg (P-Q)).trans hd))

end MAKH.Sharp
