module

public import MAKH.SharpModulus
public import MAKH.SharpAbsorb
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

@[expose] public section
open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
noncomputable section
namespace MAKH.Sharp
open MAKH.Frozen TauCeti.PDE
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "X" => Space (Fin (n+1))

/-- A uniform interior estimate with the original exponent, for equations
with one-sided affine supports. The slopes only need to be close at one
fixed scale. The parameter order separates this scale from the solution. -/
theorem exact_of_planes (p : X) {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) (U M : ℝ≥0)
    {l L b : ℝ} (hl : 0 < l) (hL : 0 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ≥0,
    ∀ (u : X → ℝ) (a : X → Matrix I I ℝ),
      (∀ x ∈ closedBall p R, ContDiffAt ℝ 3 u x) →
      (∀ x ∈ closedBall p R, |u x| ≤ U) →
      (∀ x ∈ closedBall p R, ‖Jet.d2 u x‖ ≤ M) →
      (∀ x ∈ closedBall p R, ∀ ξ : X, l * ‖ξ‖^2 ≤ ξ.ofLp ⬝ᵥ (a x *ᵥ ξ.ofLp)) →
      (∀ x ∈ closedBall p R, ∀ i j, |a x i j| ≤ b) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, dist x y ≤ δ →
        ∀ i j, |a x i j - a y i j| ≤ ε) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R,
        pair (a x) (N u x - N u y) ≤ L * dist x y ^ (α:ℝ)) →
      HolderOnWith K α (Jet.d2 u) (closedBall p (R/2)) := by
  let m := (Fintype.card I : ℝ)^2
  have hm : 0 ≤ m := by unfold m; positivity
  let Λ := max l (m*b)
  obtain ⟨C,hC,hsch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n:=n) hα hα' l Λ 0
  let ε := (1/2:ℝ) / (C*m+1)
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : C*m*ε ≤ 1/2 := by
    calc C*m*ε ≤ (C*m+1)*ε := by nlinarith
      _ = 1/2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε,he,?_⟩
  intro δ hd
  obtain ⟨K,hK⟩ := absorb (Y := X [×2]→L[ℝ] ℝ) α M hr hr' hd
    (mul_nonneg hC U.coe_nonneg) (mul_nonneg hC hL) p
  refine ⟨K,?_⟩
  intro u a hu hU hM helo hehi hosc hplane
  have hqual := qualitative hα'.le hu hM
  have hfinal : HolderOnWith K α (iteratedFDeriv ℝ 2 u) (closedBall p (R/2)) := by
    refine hK _ hqual (fun x hx => (d2_norm u x).le.trans (hM x hx)) ?_
    intro x hx r hr₀ hrd hsub H hH
    have ha : UniformlyEllipticOn (ball x (2*r)) (fun _ => a x) l Λ := by
      rw [uniformlyEllipticOn_iff]
      refine ⟨hl, le_max_left _ _, fun _ _ => ⟨fun ξ => ?_, fun v w => ?_⟩⟩
      · rw [Matrix.toQuadraticForm'_apply]
        exact helo x hx ξ
      exact (bilinear_bound (hehi x hx) v w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right l (m*b)) (norm_nonneg _)) (norm_nonneg _))
    have ha₀ (i j : I) :
        HolderOnWith 0 α (fun _ : X => a x i j) (ball x (2*r)) :=
      HolderOnWith.of_dist_le fun _ _ _ _ => by simp
    have hlin := flat_error (a := a) hL he.le
      (fun y hy z hz => hplane y (hsub hy) z (hsub hz)) (a x)
      (fun y hy => hosc x hx y (hsub hy) (by rw [dist_comm]; exact (mem_ball.1 hy).le.trans hrd))
      hH
    have hloc := hsch (u:=u) (Mu:=U) hr₀ ha ha₀ (by simp)
      (fun y hy => ((hu y (hsub hy)).of_le (by norm_num)).contDiffWithinAt)
      (fun y hy => hU y (hsub hy))
      (fun ρ hρ => ⟨H,hH.mono (closedBall_subset_ball hρ)⟩) hlin
    refine hloc.mono_const (Real.toNNReal_mono ?_)
    rw [Real.coe_toNNReal _ (by positivity)]
    change C * (_ + (L + m * ε * H)) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hsmall H.coe_nonneg]
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [dist_eq_norm, Jet.d2, TauCeti.norm_fderiv_fderiv_sub, ← dist_eq_norm]
  exact hfinal.dist_le hx hy

end MAKH.Sharp
