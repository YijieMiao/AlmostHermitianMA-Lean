module

public import MAKH.DifferenceSchauder
public import MAKH.SharpLinear
public import MAKH.FrameBounds

@[expose] public section

noncomputable section
open Set Filter Topology Metric MAKH.Chart TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.TraceSchauder

variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "X" => EuclideanSpace ℝ (Fin (n+1))
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

/-- Joint gradient and Hessian bound at an interior point, with free
interpolation length. Neither derivative needs a uniform input bound. -/
theorem interpolate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U S : Set E} {x : E} {u : E → ℝ} {α H : ℝ≥0} {M ρ : ℝ}
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hsub : S ⊆ U)
    (hh : HolderOnWith H α (iteratedFDeriv ℝ 2 u) S)
    (hM : 0 ≤ M) (hm : ∀ y ∈ S, ‖u y‖ ≤ M)
    (hr : 0 < ρ) (hr₁ : ρ ≤ 1) (hx : closedBall x (2*ρ) ⊆ S) :
    let A := 2*M/ρ^2 + 3*H*ρ^(α:ℝ)
    ‖fderiv ℝ u x‖ ≤ A ∧ ‖Jet.d2 u x‖ ≤ A ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ A := by
  intro A
  have h := HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn ho hu hsub hh hm hr hx
  refine ⟨?_,?_,h⟩
  · refine (HolderOnWith.norm_fderiv_le_of_contDiffOn ho hu hsub hh hm hr
      ((closedBall_subset_closedBall (show ρ ≤ 2*ρ by linarith)).trans hx)).trans
        (add_le_add ?_ ?_)
    · rw [div_le_div_iff₀ hr (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left (show ρ^2 ≤ 2*ρ by nlinarith) hM]
    · exact mul_le_mul (by linarith only [H.coe_nonneg]) (Real.rpow_le_rpow_of_exponent_ge
        hr hr₁ (by linarith)) (by positivity) (by positivity)
  · rwa [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at h

/-- Pick the fraction of the working radius used in interpolation. -/
theorem choose_fraction {α : ℝ} (ha : 0 < α) (G : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 3*G*κ^α ≤ 1/2 := by
  obtain ⟨κ,hκ,hκ',h⟩ := Frozen.choose_ratio (3*G) ha
  exact ⟨κ,hκ,by linarith,h⟩

/-- Scalar absorption. The local Schauder term and the far-pair term
are combined before taking the next concentric radius. -/
theorem step_arithmetic {κ C B M H r α : ℝ} (hk : 0 < κ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (hr : 0 < r) (hr₁ : r ≤ 1) (_ha : 0 < α)
    (hs : 3*(C*(2*B)+2)*κ^α ≤ 1/2) :
    let A := 2*M/(κ*r)^2 + 3*H*(κ*r)^α
    C * (r^(-(2+α)) * M + (M+2*B*A)) + 2*A * r^(-α) ≤
      1/2*H + ((C + (C*(2*B)+2)*2/κ^2)*M) * r^(-(2+α)) + C*M := by
  intro A
  have hA : 0 ≤ A := by unfold A; positivity
  have hrp : 1 ≤ r^(-α) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr₁ (show -α ≤ 0 by linarith)
  have he : A*r^(-α) = 2*M/κ^2 * r^(-(2+α)) + 3*H*κ^α := by
    unfold A
    rw [add_mul,Real.mul_rpow hk.le hr.le,Real.rpow_neg hr.le,Real.rpow_neg hr.le,
      Real.rpow_add hr,Real.rpow_two]
    field_simp
  have ha' := mul_le_mul_of_nonneg_left hrp
    (show 0 ≤ C*(2*B)*A by positivity)
  have hb' := mul_le_mul_of_nonneg_right hs hh
  have hE := congrArg (fun t : ℝ ↦ (C*(2*B)+2)*t) he
  simp only [div_eq_mul_inv] at hE hb' ⊢
  linarith only [ha',hb',hE]

/-- Product estimate for the drift. Uniformly C¹ coefficients and the
interior interpolation bound supply the Hölder constant of the source
in the principal part of the equation. -/
theorem drift_holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α M : ℝ≥0} {B A : ℝ} {S : Set E} {u f : E → ℝ}
    {b : E → (E →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) (ha : α ≤ 1)
    (hb : Frozen.Controlled b S B) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hf : HolderOnWith M α f S)
    (hu : ∀ z ∈ S, ContDiffAt ℝ 2 u z)
    (hd : ∀ z ∈ S, ‖fderiv ℝ u z‖ ≤ A ∧ ‖Jet.d2 u z‖ ≤ A) :
    HolderOnWith ⟨(M:ℝ)+2*B*A,by positivity⟩ α (fun z ↦ f z - b z (fderiv ℝ u z)) S := by
  refine HolderOnWith.of_dist_le ?_
  intro x hx y hy
  have hl : ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ A*dist x y := by
    rw [dist_eq_norm]
    exact hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hu z hz).fderiv_right (m:=1) le_rfl).differentiableAt_one)
      (fun z hz ↦ (hd z hz).2) hy hx
  have hv := ((b x - b y).le_opNorm (fderiv ℝ u x)).trans
    (mul_le_mul (hb.2 x hx y hy) (hd x hx).1 (norm_nonneg _) (by positivity))
  have hw := ((b y).le_opNorm (fderiv ℝ u x - fderiv ℝ u y)).trans
    (mul_le_mul (hb.1 y hy) hl (norm_nonneg _) hB)
  have he : b x (fderiv ℝ u x) - b y (fderiv ℝ u y) =
      (b x-b y) (fderiv ℝ u x) + b y (fderiv ℝ u x - fderiv ℝ u y) := by
    rw [map_sub,_root_.sub_apply]
    abel
  have hpow : dist x y ≤ dist x y ^ (α:ℝ) := by
    rcases eq_or_lt_of_le (dist_nonneg (x:=x) (y:=y)) with h|h
    · exact h.ge.trans (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_ge h (hdiam x hx y hy)
      (show (α:ℝ) ≤ 1 by exact_mod_cast ha)
  rw [dist_eq_norm,sub_sub_sub_comm,he]
  refine (norm_sub_le _ _).trans ((add_le_add ((dist_eq_norm _ _).symm.trans_le
    (hf.dist_le hx hy)) ((norm_add_le _ _).trans (add_le_add hv hw))).trans ?_)
  change _ ≤ ((M:ℝ)+2*B*A) * dist x y ^ (α:ℝ)
  linarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*B*A by positivity)]

end MAKH.TraceSchauder
