module

public import MAKH.SharpMA
public import MAKH.FrozenChainChart
public import MAKH.Holder

@[expose] public section
open Matrix Set Metric MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
noncomputable section
namespace MAKH.Sharp
open MAKH.Frozen
variable {ι V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [PseudoMetricSpace Y]

theorem coordinate_bound {S : X → Set V} {u : X → V → ℝ}
    {Γ : X → V → V →L[ℝ] V →L[ℝ] V} {Q : X → V → V →L[ℝ] V}
    {j : X} {p : V} (hp : p ∈ S j)
    {M K N H₀ : ℝ} (hM : 0 < M) (hK : 0 ≤ K) (hN : 0 ≤ N) (h₀ : 0 ≤ H₀)
    (hfin : BddAbove (chartValues S u Γ Q)) (hH : sSup (chartValues S u Γ Q) ≤ H₀)
    (hg : ‖fderiv ℝ (u j) p‖ ≤ K) (hΓ : ‖Γ j p‖ ≤ N)
    (hQ : ∀ v, ‖v‖ ≤ 1 → ∃ w, ‖w‖ ≤ 1 ∧ M • Q j p w = v) :
    ‖Jet.d2 (u j) p‖ ≤ M^2 * H₀ + K*N := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  obtain ⟨v',hv',he⟩ := hQ v hv.le
  obtain ⟨w',hw',he'⟩ := hQ w hw.le
  have hb : |Chart.realHessian (Γ j p) (u j) p (Q j p v') (Q j p w')| ≤ H₀ :=
    (le_csSup hfin ⟨⟨j,p,hp⟩,v',w',hv',hw',rfl⟩).trans hH
  have hb' : |Chart.realHessian (Γ j p) (u j) p v w| ≤ M^2 * H₀ := by
    rw [← he,← he']
    unfold Chart.realHessian at *
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, ← mul_sub] 
    rw [abs_mul, abs_mul, abs_of_pos hM, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hM.le) hM.le
  have ht := (((Γ j p) v).unit_le_opNorm w hw.le).trans
    (((Γ j p).unit_le_opNorm v hv.le).trans hΓ)
  have hlow := ((fderiv ℝ (u j) p).le_opNorm (Γ j p v w)).trans
    (mul_le_mul hg ht (norm_nonneg _) hK)
  rw [Real.norm_eq_abs] at hlow ⊢
  unfold Chart.realHessian at hb'
  have hsum := (abs_add_le _ _).trans (add_le_add hb' hlow)
  rw [sub_add_cancel] at hsum
  exact hsum

omit [InnerProductSpace ℝ V] in
theorem power_log_ratio {p : V} {R C L : ℝ} {α K : ℝ≥0} {b : ℝ}
    {F : Y → ℝ} {G : V → ℝ} {ψ : V → Y}
    (hα : α ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 2*R ≤ 1)
    (hF : HolderWith K α F)
    (hG : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, |G x - G y| ≤ C * dist x y)
    (hψ : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, dist (ψ x) (ψ y) ≤ L * dist x y) :
    HolderOnWith ((K:ℝ) * L ^ (α:ℝ) + C).toNNReal α
      (fun x => F (ψ x) + b - G x) (closedBall p R) := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hd : dist x y ≤ 1 := by
    linarith [dist_triangle_right x y p, mem_closedBall.1 hx, mem_closedBall.1 hy]
  have hf := hF.dist_le_of_le (hψ x hx y hy)
  rw [Real.dist_eq, Real.mul_rpow hL dist_nonneg] at hf
  have hh : dist x y ≤ dist x y ^ (α:ℝ) := by
    rcases dist_nonneg (x:=x) (y:=y) |>.eq_or_lt with he|he
    · exact he.ge.trans (Real.rpow_nonneg dist_nonneg _)
    simpa using Real.rpow_le_rpow_of_exponent_ge he hd (show (α:ℝ) ≤ 1 by exact_mod_cast hα)
  rw [Real.dist_eq, sub_sub_sub_comm,add_sub_add_right_eq_sub,Real.coe_toNNReal _ (by positivity),
    add_mul,mul_assoc]
  exact (abs_sub _ _).trans
    (add_le_add hf ((hG x hx y hy).trans (mul_le_mul_of_nonneg_left hh hC)))

end MAKH.Sharp
